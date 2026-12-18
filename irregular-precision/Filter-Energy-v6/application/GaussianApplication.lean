import AllPrefixes
import CodingReduction
import MaskedPiece
import SparseCount
import RestartApplication

open MeasureTheory Real Finset Filter
noncomputable section
namespace Irregular.FilterChain
variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    (d : FilterChain p q κ)

structure Aligns (r : Resets) (o : ℕ) (w : Record A) (u : ℝ) (F V : ℕ → ℝ) : Prop where
  start : ∀ i, d.s i = r.s (o+i)
  fee : ∀ i, (d.block i).G = r.g (lastDate r (o+i)+1)
  scale : ∀ i, ∀ j ∈ Icc (d.s i) (d.n i), (d.block i).V w.1 j = V j
  score : ∀ i, ∀ j ∈ Icc (d.s i) (d.n i),
    (∑ k ∈ Icc (d.s i) j, log ((d.block i).L w.1 (d.coord i w.1 u) k (w.2 k))) =
      F j - F (r.s (o+i)-1)

variable {d} {r : Resets} {o : ℕ} {w : Record A} {u : ℝ} {F V : ℕ → ℝ}

theorem Aligns.window (h : d.Aligns r o w u F V) (i : ℕ) :
    (blockWindow r (o+i)).times = Icc (d.s i) (d.n i) := by
  simp only [blockWindow,lastDate,Nat.add_assoc,← h.start,d.start,Nat.add_sub_cancel]

theorem Aligns.gain (h : d.Aligns r o w u F V) (i : ℕ) :
    roundedGain (blockWindow r (o+i)) (fun t => F t-F (r.s (o+i)-1)) V
      (r.g (lastDate r (o+i)+1)) = max (d.realized w u i : ℝ) 0 := by
  unfold roundedGain realized peak
  rw [Int.cast_max,Int.cast_zero,← h.fee]
  apply congrArg (fun t : ℝ => max ((⌈t⌉ : ℤ) : ℝ) 0)
  apply Finset.sup'_congr _ (h.window i)
  intro j hj
  rw [h.window i] at hj
  rw [h.score i j hj,h.scale i j hj]
  rfl

theorem Aligns.charges (h : d.Aligns r o w u F V) (i : ℕ) :
    historyCharge (d.realized w u) i ≤
      budget (blockWindow r) (fun j t => F t-F (r.s j-1)) V
        (fun j => r.g (lastDate r j+1)) (o+i) := by
  unfold historyCharge budget
  rw [sum_range_add]
  simp only [h.gain]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by
    unfold roundedGain
    rw [Int.cast_max,Int.cast_zero]
    exact le_max_right _ _)

theorem Aligns.safe (h : d.Aligns r o w u F V) (hs : safePrefixes r F V) :
    ∀ᶠ i in atTop, d.logSafe (d.realized w u) i (d.n i) w (d.coord i w.1 u) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop m] with i hi j hj
  have hb := hm (o+i) (hi.trans (Nat.le_add_left _ _)) j (by rw [h.window];exact hj)
  unfold budgetCap
  rw [h.score i j hj,h.scale i j hj]
  linarith only [hb,h.charges i]

end Irregular.FilterChain
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
open ProbabilityTheory
variable {ι τ : Type*} {C : ℝ}

namespace Restarts
variable (c : Restarts p q κ ι τ C)

open Filter
open scoped Topology

theorem grows_cubic {χ : ℝ} (hχ : 0 < χ) {V : ℕ → ℝ}
    (h : Tendsto (fun t : ℕ => V t/(t:ℝ)) atTop (𝓝 χ)) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^(1/3:ℝ) ≤ V t := by
  have hr : Tendsto (fun t : ℕ => (t:ℝ)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (lt_mem_nhds (half_lt_self hχ)),
    hr.eventually (eventually_ge_atTop (1/(χ/2))),eventually_gt_atTop 0] with t ha hb ht
  have ht' : 0 < (t:ℝ) := by positivity
  have hu := (lt_div_iff₀ ht').mp ha
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hχ)).mp hb)
    (show 0 ≤ (t:ℝ)^(1/3:ℝ) by positivity)
  rw [one_mul,mul_right_comm,← Real.rpow_add ht',show (2/3:ℝ)+1/3 = 1 by norm_num,
    Real.rpow_one,mul_comm] at hm
  exact hm.trans hu.le



theorem safe_meas : MeasurableSet {z : (Scales × ℝ) × Letters A |
    ∀ᶠ k in atTop, (c.D 0).logSafe ((c.D 0).realized (z.1.1,z.2) z.1.2)
      k ((c.D 0).n k) (z.1.1,z.2) ((c.D 0).coord k z.1.1 z.1.2)} := by
  have he : {z : (Scales × ℝ) × Letters A |
    ∀ᶠ k in atTop, (c.D 0).logSafe ((c.D 0).realized (z.1.1,z.2) z.1.2)
      k ((c.D 0).n k) (z.1.1,z.2) ((c.D 0).coord k z.1.1 z.1.2)} =
        (⋂ m, c.lateFailure m)ᶜ := by
    ext z
    simp [lateFailure,eventually_atTop]
  rw [he]
  exact (MeasurableSet.iInter c.lateFailure_measurable).compl

theorem grows_meas : MeasurableSet {x : Scales | ∀ᶠ m in atTop,
    (c.date m:ℝ)^(1/3:ℝ) ≤ ((c.D 0).block m).V x (c.date m)} := by
  simp only [eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const (((c.D 0).block m).hv _)

end Restarts
end FilterChain
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
open ProbabilityTheory
variable {ι τ : Type*} {C : ℝ}

namespace Restarts
variable (c : Restarts p q κ ι τ C)

open Filter
open scoped Topology
variable [Countable A] [MeasurableSingletonClass A]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem from_scores (r : Resets) (o : ℕ)
    (Z : Ω → (Scales × ℝ) × Letters A) (hz : MeasurePreserving Z μ (c.law 0))
    (F V : Ω → ℕ → ℝ) {χ : ℝ} (hχ : 0 < χ)
    (ha : ∀ᵐ ω ∂μ, (c.D 0).Aligns r o ((Z ω).1.1,(Z ω).2) (Z ω).1.2 (F ω) (V ω))
    (hs : ∀ᵐ ω ∂μ, safePrefixes r (F ω) (V ω))
    (hv : ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ => V ω t/(t:ℝ)) atTop (𝓝 χ)) :
    c.SafeEventually ∧ (∀ᵐ w ∂recordLaw p q, ∀ᶠ m in atTop,
      (c.date m:ℝ)^(1/3:ℝ) ≤ c.visibleScale m w) := by
  constructor
  · unfold SafeEventually
    rw [← hz.map_eq]
    apply (ae_map_iff hz.measurable.aemeasurable c.safe_meas).mpr
    filter_upwards [ha,hs] with ω h h'
    exact h.safe h'
  have hw : MeasurePreserving Prod.fst (recordLaw p q) (Measure.infinitePi p) :=
    measurePreserving_fst
  have hx := (c.scales_preserved 0).comp hz
  suffices h : ∀ᵐ x ∂Measure.infinitePi p, ∀ᶠ m in atTop,
      (c.date m:ℝ)^(1/3:ℝ) ≤ ((c.D 0).block m).V x (c.date m) from
    hw.quasiMeasurePreserving.ae h
  rw [← hx.map_eq]
  apply (ae_map_iff hx.measurable.aemeasurable c.grows_meas).mpr
  filter_upwards [ha,hv] with ω h h'
  filter_upwards [c.dates_grow.2.eventually (grows_cubic hχ h')] with m hm
  exact hm.trans_eq (h.scale m (c.date m)
    (mem_Icc.mpr ⟨((c.D 0).block m).hsn,le_rfl⟩)).symm

end Restarts
end FilterChain
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
open ProbabilityTheory
variable {ι τ : Type*} {C : ℝ}

namespace Restarts
variable (c : Restarts p q κ ι τ C)

variable [Countable A] [MeasurableSingletonClass A]
variable {B : Type*} [MeasurableSpace B]

/-- Finite Gaussian mass implies conditional absolute continuity for a
calibrated chain with compatible block scores on the coupling space. -/
theorem gaussian_absolute_continuity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (r : Resets) (O : Set ℕ) (I v χ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (L L' U U' : ℕ → Ω → ℝ) (E : ℕ → Set Ω)
    (hs : Summable fun j => μ.real (E j))
    (hL : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, L j ω = L' j ω)
    (hA : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, |U j ω - U' j ω| ≤ 1/(j:ℝ)^2)
    (hf : EndpointCoupling μ X L' O 0 I (√v))
    (hg : EndpointCoupling μ X U' Set.univ 1 χ σ)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hx : γ < χ) (hq : ∀ j : ℕ, r.g j ≤ γ*j)
    (hp : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → j ∈ O → L j ω ≤ M)
    (hsum : Summable (maskedMass r O I v χ σ))
    (o : ℕ) (Z : Ω → (Scales × ℝ) × Letters A) (hz : MeasurePreserving Z μ (c.law 0))
    (V : Ω → ℕ → ℝ)
    (ha : ∀ᵐ ω ∂μ, (c.D 0).Aligns r o ((Z ω).1.1,(Z ω).2) (Z ω).1.2
      (maskedSum L O ω) (V ω))
    (hV : ∀ᵐ ω ∂μ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ t, |V ω t-maskedSum U Set.univ ω t| ≤ D*log (2+(t:ℝ)))
    {M₀ : ℝ} (hm₀ : 0 ≤ M₀) (ht : c.StartsBounded M₀)
    (ν : Measure B) [IsProbabilityMeasure ν] (Q : Kernel B (Letters A)) [IsMarkovKernel Q]
    (f : Scales → B) (hfSide : MeasurePreserving f (Measure.infinitePi p) ν)
    (hr : ∀ m, (c.R m).Side f)
    (n : ℕ) (hlegal : ∀ᵐ z ∂(ν ⊗ₘ Q), z.2 ∈ legal q)
    (hQ : (ν ⊗ₘ Q).map (sideDrop n) = ((c.law 0).map (projected f)).map (sideDrop n)) :
    (ν ⊗ₘ Q) ≪ ν.prod (Measure.infinitePi q) ∧
    ∀ᵐ v ∂ν, Q v ≪ Measure.infinitePi q ∧
      ∀ E, InCompletedTail (Q v) E → Q v E = 0 ∨ Q v Eᶜ = 0 := by
  have hu := copied_filter_and_tickets hm hi hl r O I v χ hσ L L' U U' E hs hL hA hf hg
    hγ hM hd hx hq hp
  have hs' : ∀ᵐ ω ∂μ, safePrefixes r (maskedSum L O ω) (V ω) := by
    filter_upwards [hu,hV] with ω h h'
    exact h.1 hsum (V ω) h'
  obtain ⟨hcap,hvis⟩ := c.from_scores r o Z hz (maskedSum L O) V (hγ.trans_lt hx) ha hs' (by
    filter_upwards [visible_copy_scale U U' E hs hA hg,hV] with ω h h'
    obtain ⟨D,hD,hV'⟩ := h'
    exact visible_scale h hD hV')
  exact c.suffix_absolute_continuity hm₀ ht hvis hcap ν Q f hfSide hr n hlegal hQ

end Restarts
end FilterChain
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular.FilterChain
open scoped Classical
variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    (d : FilterChain p q κ)

def trimLog (B x : ℝ) := max (-B) (min B (log x))

def visibleSum (J : Set ℕ) (B : ℝ) (x : Scales) (t : ℕ) :=
  ∑ j ∈ Icc 1 t, if j ∈ J then 0 else trimLog B (x j)

theorem trim_bound {B : ℝ} (hb : 0 ≤ B) (x : ℝ) : |trimLog B x| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_nonpos.mpr hb |>.trans hb) (min_le_left _ _)⟩

theorem visible_bound (J : Set ℕ) {B : ℝ} (hb : 0 ≤ B) (x : Scales) (t : ℕ) :
    |visibleSum J B x t| ≤ (t:ℝ)*B := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ Icc 1 t, B := by
      apply sum_le_sum
      intro j _
      split
      · simpa only [abs_zero] using hb
      · exact trim_bound hb _
    _ = _ := by simp [Nat.card_Icc]

theorem visible_measurable (J : Set ℕ) (B : ℝ) (t : ℕ) :
    Measurable fun x => visibleSum J B x t := by
  apply Finset.measurable_fun_sum
  intro j _
  by_cases hj : j ∈ J
  · simp only [ite_eq_left hj]
    exact measurable_const
  simp only [ite_eq_right hj,trimLog]
  fun_prop

theorem visible_report (J : Set ℕ) (B : ℝ) {j : ℕ} (hj : j ∈ J) (x : Scales) (a : ℝ) :
    visibleSum J B (Function.update x j a) = visibleSum J B x := by
  funext t
  apply sum_congr rfl
  intro k _
  by_cases hk : k = j
  · simp [hk,hj]
  rw [Function.update_of_ne hk]

theorem visible_past (J : Set ℕ) (B : ℝ) (t : ℕ) :
    UsesThrough t (fun x => visibleSum J B x t) := by
  intro x x' h
  apply sum_congr rfl
  intro j hj
  rw [h _ (mem_Icc.mp hj).2]

theorem cover_visible (J : Set ℕ) {B L : ℝ} (hb : 0 ≤ B) (hl : 0 ≤ L)
    (hg : ∀ i, 0 ≤ (d.block i).G)
    (hL : ∀ i x u, ∀ j ∈ Icc (d.s i) (d.n i), ∀ a, |log ((d.block i).L x u j a)| ≤ L)
    (hV : ∀ i x, ∀ j ∈ Icc (d.s i) (d.n i), (d.block i).V x j = visibleSum J B x j) :
    d.Covers (fun i => classRange (d.n i) L ((d.n i:ℝ)*B)) := by
  refine d.covers_range _ _ (fun _ => hl) (fun i => by positivity) hg hL ?_
  intro i x j hj
  rw [hV i x j hj]
  exact (visible_bound J hb x j).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hj).2) hb)

end Irregular.FilterChain
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular.FilterChain

theorem range_linear (n : ℕ) {L B : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ B) :
    ((classRange n L ((n:ℝ)*B)).card:ℝ) ≤ (2*L+2*B+3)*(2+(n:ℝ)) := by
  let x := ((n+1:ℕ):ℝ)*L+(n:ℝ)*B
  have hx : 0 ≤ x := by unfold x; positivity
  have hh : (0:ℤ) ≤ ⌈x⌉ := Int.ceil_nonneg hx
  change ((Icc (-⌈x⌉) ⌈x⌉).card:ℝ) ≤ _
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  have hu := Int.ceil_lt_add_one x
  unfold x at hu ⊢
  push_cast at hu ⊢
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem range_polynomial {L B : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n t : ℕ, n ≤ t →
      ((classRange n L ((n:ℝ)*B)).card:ℝ) ≤ exp (K*log (2+(t:ℝ))) := by
  let M := 2*L+2*B+3
  have hm : 1 ≤ M := by unfold M; linarith
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have hd : 0 < log 2 := Real.log_pos (by norm_num)
  have hM := log_nonneg hm
  refine ⟨log M / log 2 + 1,by positivity,?_⟩
  intro n t ht
  have ha : M ≤ exp (log M / log 2 * log (2+(t:ℝ))) := by
    rw [← log_le_iff_le_exp hp]
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ 2+(t:ℝ) by simp)
    exact (div_mul_cancel₀ (log M) hd.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hh (div_nonneg hM hd.le))
  rw [add_mul,one_mul,exp_add,exp_log (by positivity)]
  exact (range_linear n hl hb).trans
    (mul_le_mul ha (add_le_add le_rfl (Nat.cast_le.mpr ht)) (by positivity) (exp_pos _).le)

end Irregular.FilterChain
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular.FilterChain
open scoped Classical

theorem visible_error {Ω : Type*} (U : ℕ → Ω → ℝ) (ω : Ω) (x : Scales) (J : Set ℕ)
    {B K : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hc : ∀ t : ℕ, (((Icc 1 t).filter (· ∈ J)).card : ℝ) ≤ K*log (2+(t:ℝ)))
    (hu : ∀ j : ℕ, 1 ≤ j → |U j ω| ≤ B)
    (hx : ∀ j : ℕ, 1 ≤ j → j ∉ J → log (x j) = U j ω) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t, |visibleSum J B x t-maskedSum U Set.univ ω t| ≤ D*log (2+(t:ℝ)) := by
  refine ⟨K*B,mul_nonneg hk hb,fun t => ?_⟩
  rw [visibleSum,maskedSum_univ,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ Icc 1 t, if j ∈ J then B else 0 := by
      refine sum_le_sum fun j hj => ?_
      have hj' := (mem_Icc.mp hj).1
      have h := hu j hj'
      by_cases he : j ∈ J
      · simp only [ite_eq_left he,zero_sub,abs_neg]
        exact h
      rw [ite_eq_right he,ite_eq_right he,trimLog,hx j hj' he,
        min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1,sub_self,abs_zero]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_right_comm K]
      exact mul_le_mul_of_nonneg_right (hc t) hb

end Irregular.FilterChain
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular.FilterChain
open scoped Classical
variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    (d : FilterChain p q κ) {Ω : Type*}

theorem align_letters (r : Resets) (o : ℕ) (w : Record A) (u : ℝ)
    (L : ℕ → Ω → ℝ) (O : Set ℕ) (ω : Ω) (V : ℕ → ℝ)
    (hstart : ∀ i, d.s i = r.s (o+i))
    (hfee : ∀ i, (d.block i).G = r.g (lastDate r (o+i)+1))
    (hscale : ∀ i, ∀ j ∈ Icc (d.s i) (d.n i), (d.block i).V w.1 j = V j)
    (hL : ∀ i, ∀ j ∈ Icc (d.s i) (d.n i),
      log ((d.block i).L w.1 (d.coord i w.1 u) j (w.2 j)) = if j ∈ O then L j ω else 0) :
    d.Aligns r o w u (maskedSum L O ω) V := by
  refine ⟨hstart,hfee,hscale,?_⟩
  intro i j hj
  have hs := (mem_Icc.mp hj).1
  have hp : 0 < d.s i := by rw [hstart];exact (block_bounds r _).1
  have h := masked_increment L O ω 0 (show d.s i-1 ≤ j by omega)
  simp only [zero_mul,sub_zero] at h
  have he : Ioc (d.s i-1) j = Icc (d.s i) j := by
    ext k
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [← hstart,h,he,Finset.sum_filter]
  exact sum_congr rfl (fun k hk => hL i k (Icc_subset_Icc le_rfl (mem_Icc.mp hj).2 hk))

end Irregular.FilterChain
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
open ProbabilityTheory
variable {ι τ : Type*} {C : ℝ}

namespace Restarts
variable (c : Restarts p q κ ι τ C)

variable [Countable A] [MeasurableSingletonClass A]
variable {B : Type*} [MeasurableSpace B]

open scoped Classical

theorem thinned_absolute_continuity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (r : Resets) (O : Set ℕ) (I v χ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (L L' U U' : ℕ → Ω → ℝ) (E : ℕ → Set Ω)
    (hs : Summable fun j => μ.real (E j))
    (hL : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, L j ω = L' j ω)
    (hA : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, |U j ω - U' j ω| ≤ 1/(j:ℝ)^2)
    (hf : EndpointCoupling μ X L' O 0 I (√v))
    (hg : EndpointCoupling μ X U' Set.univ 1 χ σ)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hx : γ < χ) (hq : ∀ j : ℕ, r.g j ≤ γ*j)
    (hp : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → j ∈ O → L j ω ≤ M)
    (hsum : Summable (maskedMass r O I v χ σ))
    (o : ℕ) (Z : Ω → (Scales × ℝ) × Letters A) (hz : MeasurePreserving Z μ (c.law 0))
    {H : ℝ} (hh : 0 ≤ H)
    (hu : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → |U j ω| ≤ H)
    (hX : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → j ∉ hiddenDates r → log ((Z ω).1.1 j) = U j ω)
    (hstart : ∀ i, (c.D 0).s i = (sparseResets r).s (o+i))
    (hfee : ∀ i, ((c.D 0).block i).G = r.g (lastDate (sparseResets r) (o+i)+1))
    (hscale : ∀ i x, ∀ j ∈ Icc ((c.D 0).s i) ((c.D 0).n i),
      ((c.D 0).block i).V x j = visibleSum (hiddenDates r) H x j)
    (hletter : ∀ᵐ ω ∂μ, ∀ i, ∀ j ∈ Icc ((c.D 0).s i) ((c.D 0).n i),
      log (((c.D 0).block i).L (Z ω).1.1 ((c.D 0).coord i (Z ω).1.1 (Z ω).1.2) j ((Z ω).2 j)) =
        if j ∈ O then L j ω else 0)
    {M₀ : ℝ} (hm₀ : 0 ≤ M₀) (ht : c.StartsBounded M₀)
    (ν : Measure B) [IsProbabilityMeasure ν] (Q : Kernel B (Letters A)) [IsMarkovKernel Q]
    (f : Scales → B) (hfSide : MeasurePreserving f (Measure.infinitePi p) ν)
    (hr : ∀ m, (c.R m).Side f)
    (n : ℕ) (hlegal : ∀ᵐ z ∂(ν ⊗ₘ Q), z.2 ∈ legal q)
    (hQ : (ν ⊗ₘ Q).map (sideDrop n) = ((c.law 0).map (projected f)).map (sideDrop n)) :
    (ν ⊗ₘ Q) ≪ ν.prod (Measure.infinitePi q) ∧
    ∀ᵐ v ∂ν, Q v ≪ Measure.infinitePi q ∧
      ∀ E, InCompletedTail (Q v) E → Q v E = 0 ∨ Q v Eᶜ = 0 := by
  let V := fun ω => visibleSum (hiddenDates r) H (Z ω).1.1
  refine c.gaussian_absolute_continuity hm hi hl (sparseResets r) O I v χ hσ L L' U U'
    E hs hL hA hf hg hγ hM hd hx hq hp ((thinning_iff r O I v χ σ).mpr hsum)
    o Z hz V ?_ ?_ hm₀ ht ν Q f hfSide hr n hlegal hQ
  · filter_upwards [hletter] with ω h
    exact (c.D 0).align_letters (sparseResets r) o _ _ L O ω (V ω) hstart hfee
      (fun i => hscale i _) h
  filter_upwards [hu,hX] with ω hb hx'
  exact visible_error U ω _ (hiddenDates r) hh (sparse_rate_pos r).le (sparse_date_count r) hb hx'

end Restarts
end FilterChain
end Irregular
end

#print axioms Irregular.FilterChain.Aligns.window
#print axioms Irregular.FilterChain.Aligns.gain
#print axioms Irregular.FilterChain.Aligns.charges
#print axioms Irregular.FilterChain.Aligns.safe
#print axioms Irregular.FilterChain.Restarts.grows_cubic
#print axioms Irregular.FilterChain.Restarts.safe_meas
#print axioms Irregular.FilterChain.Restarts.grows_meas
#print axioms Irregular.FilterChain.Restarts.from_scores
#print axioms Irregular.FilterChain.Restarts.gaussian_absolute_continuity
#print axioms Irregular.FilterChain.trim_bound
#print axioms Irregular.FilterChain.visible_bound
#print axioms Irregular.FilterChain.visible_measurable
#print axioms Irregular.FilterChain.visible_report
#print axioms Irregular.FilterChain.visible_past
#print axioms Irregular.FilterChain.cover_visible
#print axioms Irregular.FilterChain.range_linear
#print axioms Irregular.FilterChain.range_polynomial
#print axioms Irregular.FilterChain.visible_error
#print axioms Irregular.FilterChain.align_letters
#print axioms Irregular.FilterChain.Restarts.thinned_absolute_continuity
