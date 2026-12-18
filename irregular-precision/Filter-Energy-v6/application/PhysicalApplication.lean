import LabelPartition
import ProductChannel
import SparseCount
import RestartApplication
import SeedApplication
import GaussianApplication
import RawApplication

open MeasureTheory Real Finset
noncomputable section
namespace Irregular.FilterChain
open scoped Classical

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    (d : FilterChain p q κ)

def productPhase (x : Scales) (w : ℝ) (t : ℕ) := exp w * ∏ j ∈ Icc 1 t, x j

def goodPath (H : ℝ) (x : Scales) : Prop :=
  ∀ j : ℕ, 1 ≤ j → 0 < x j ∧ |log (x j)| ≤ H

theorem visible_succ (J : Set ℕ) {H : ℝ} {x : Scales} (h : goodPath H x) (t : ℕ) :
    visibleSum J H x (t+1) = visibleSum J H x t +
      if t+1 ∈ J then 0 else log (x (t+1)) := by
  have hb := abs_le.mp (h (t+1) (Nat.succ_pos t)).2
  unfold visibleSum
  rw [sum_Icc_succ_top (Nat.succ_pos t)]
  simp only [trimLog,min_eq_right hb.2,max_eq_right hb.1]

theorem prod_phase_exp {H : ℝ} {x : Scales} (h : goodPath H x) (w : ℝ) (t : ℕ) :
    productPhase x w t = exp (w + ∑ j ∈ Icc 1 t, log (x j)) := by
  rw [productPhase,exp_add,exp_sum]
  congr 1
  exact prod_congr rfl fun j hj => (exp_log (h j (mem_Icc.mp hj).1).1).symm

theorem hidden_next {s : ℕ → ℕ} (hs : StrictMono s) (i t : ℕ)
    (ha : s i ≤ t) (hb : t+1 < s (i+1)) : t+1 ∉ Set.range s := by
  rintro ⟨k,h⟩
  by_cases hk : k ≤ i
  · have := hs.monotone hk; omega
  have : s (i+1) ≤ s k := hs.monotone (Nat.lt_of_not_ge hk)
  omega

theorem split_log {H : ℝ} {x : Scales} (h : goodPath H x)
    (hp : 0 < d.s 0) (hs : StrictMono d.s) (w : ℝ) (i : ℕ) :
    ∀ t ∈ Icc (d.s i) (d.n i),
      visibleSum (Set.range d.s) H x t + d.coord i x (w+log (x (d.s 0))) =
        w + ∑ j ∈ Icc 1 t, log (x j) := by
  have extend (k : ℕ) (he : visibleSum (Set.range d.s) H x (d.s k) +
      d.coord k x (w+log (x (d.s 0))) = w + ∑ j ∈ Icc 1 (d.s k), log (x j)) :
      ∀ t ∈ Icc (d.s k) (d.n k),
        visibleSum (Set.range d.s) H x t + d.coord k x (w+log (x (d.s 0))) =
          w + ∑ j ∈ Icc 1 t, log (x j) := by
    intro t ht
    obtain ⟨ha,hb⟩ := mem_Icc.mp ht
    clear ht
    induction t,ha using Nat.le_induction with
    | base => exact he
    | succ t ha ih =>
      have hlt := hidden_next hs k t ha (by rw [d.start];omega)
      rw [visible_succ _ h,ite_eq_right hlt,sum_Icc_succ_top (Nat.succ_pos t)]
      linarith only [ih (by omega)]
  induction i with
  | zero =>
    apply extend
    have hs' : d.s 0 - 1 + 1 = d.s 0 := by omega
    have hv := visible_succ (Set.range d.s) h (d.s 0 - 1)
    rw [hs',ite_eq_left (Set.mem_range_self (f:=d.s) 0),add_zero] at hv
    have hl : visibleSum (Set.range d.s) H x (d.s 0 - 1) =
        ∑ j ∈ Icc 1 (d.s 0 - 1), log (x j) := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨ha,hb⟩ := mem_Icc.mp hj
      have hn : j ∉ Set.range d.s := by
        rintro ⟨k,hk⟩
        have := hs.monotone (Nat.zero_le k)
        omega
      have hu := abs_le.mp (h j ha).2
      rw [ite_eq_right hn,trimLog,min_eq_right hu.2,max_eq_right hu.1]
    have ht := sum_Icc_succ_top (Nat.succ_pos (d.s 0 - 1)) (fun j => log (x j))
    rw [hs'] at ht
    rw [hv,hl,coord,ht]
    ring
  | succ k ih =>
    apply extend
    have hn : d.n k+1 ∈ Set.range d.s := ⟨k+1,d.start k⟩
    rw [d.start,visible_succ _ h,ite_eq_left hn,add_zero,coord,
      sum_Icc_succ_top (Nat.succ_pos _)]
    linarith only [ih (d.n k) (mem_Icc.mpr ⟨(d.block k).hsn,le_rfl⟩)]

end Irregular.FilterChain
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular.FilterChain
open scoped Classical

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    (d : FilterChain p q κ)

def location (J : Set ℕ) (H : ℝ) (x : Scales) (u : ℝ) (j : ℕ) :=
  if j ∈ J then exp (visibleSum J H x j+u) else exp (visibleSum J H x (j-1)+u) * x j

theorem location_eq (J : Set ℕ) {H : ℝ} {x : Scales} (h : goodPath H x)
    (u : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    location J H x u j = exp (visibleSum J H x j + u) := by
  by_cases he : j ∈ J
  · exact ite_eq_left he
  have hh := visible_succ J h (j-1)
  rw [Nat.sub_add_cancel hj,ite_eq_right he] at hh
  rw [location,ite_eq_right he,hh,add_right_comm,exp_add _ (log (x j)),exp_log (h j hj).1]

theorem location_hidden (J : Set ℕ) {j : ℕ} (hj : j ∈ J)
    (H : ℝ) (x : Scales) (v u : ℝ) (k : ℕ) :
    location J H (Function.update x j v) u k = location J H x u k := by
  unfold location
  rw [visible_report J H hj x v]
  by_cases he : k ∈ J
  · rw [ite_eq_left he,ite_eq_left he]
  rw [Function.update_of_ne (show k ≠ j from fun h => he (h.symm ▸ hj))]

theorem location_physical {H : ℝ} {x : Scales} (h : goodPath H x)
    (hp : 0 < d.s 0) (hs : StrictMono d.s) (w : ℝ)
    (i t : ℕ) (ht : t ∈ Icc (d.s i) (d.n i)) :
    location (Set.range d.s) H x (d.coord i x (w+log (x (d.s 0)))) t =
      productPhase x w t := by
  have h₀ : 1 ≤ t := (hp.trans_le (hs.monotone (Nat.zero_le i))).trans_le (mem_Icc.mp ht).1
  rw [location_eq _ h _ h₀,d.split_log h hp hs w i t ht,prod_phase_exp h w t]

end Irregular.FilterChain
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
open scoped Classical
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Fintype I]

structure Rows (I A : Type*) [Fintype I] [MeasurableSpace A] where
  left : I → ℝ
  right : I → ℝ
  label : ℝ → I
  partition : LabelPartition univ left right label
  endpoints : ∀ i, 0 ≤ left i ∧ left i < right i ∧ right i ≤ 1
  W : I → Measure A
  stochastic : ∀ i, IsProbabilityMeasure (W i)
  ref : Measure A
  normalized : IsProbabilityMeasure ref
  positive : ∀ y : A, ref {y} ≠ 0
  mixture : ∀ y : A, ref.real {y} = ∑ i, (right i-left i)*(W i).real {y}

namespace Rows
variable (b : Rows I A)
attribute [instance] Rows.stochastic Rows.normalized

def row (t : ℝ) := b.W (b.label (Int.fract t))
def ratio (t : ℝ) (y : A) := (b.row t).real {y}/b.ref.real {y}
instance row_prob (t : ℝ) : IsProbabilityMeasure (b.row t) := b.stochastic _

omit [MeasurableSingletonClass A] [Fintype A] in
theorem positive_real (y : A) : 0 < b.ref.real {y} :=
  ENNReal.toReal_pos (b.positive y) (measure_ne_top _ _)

omit [MeasurableSingletonClass A] [Fintype A] in
theorem nonneg (t : ℝ) (y : A) : 0 ≤ b.ratio t y :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem tilt (t : ℝ) : b.ref.withDensity (fun y => ENNReal.ofReal (b.ratio t y)) = b.row t := by
  apply Measure.ext_of_singleton
  intro y
  rw [withDensity_apply _ (measurableSet_singleton _),lintegral_singleton]
  have h := b.positive_real y
  have he : ENNReal.ofReal (b.ref.real {y}) = b.ref {y} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [← he,← ENNReal.ofReal_mul (b.nonneg t y),ratio,div_mul_cancel₀ _ h.ne']
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem mean (t : ℝ) : ∫ y, b.ratio t y ∂b.ref = 1 := by
  have hi : Integrable (b.ratio t) b.ref := Integrable.of_finite
  have h := congrArg (fun m : Measure A => m Set.univ) (b.tilt t)
  simp only [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,measure_univ] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (b.nonneg t))] at h
  exact (ENNReal.ofReal_eq_one.mp h)

end Rows
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
open scoped Classical
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Fintype I]
namespace Rows
open FilterChain ProbabilityTheory
variable (b : Rows I A) (O : Set ℕ)

omit [MeasurableSingletonClass A] [Fintype A] in
theorem log_upper {M : ℝ} (hm : 0 ≤ M) (hu : ∀ y, log (1/b.ref.real {y}) ≤ M)
    (t : ℝ) (y : A) : log (b.ratio t y) ≤ M := by
  rcases (b.nonneg t y).eq_or_lt with h|h
  · rw [← h,log_zero]; exact hm
  exact (log_le_log h (div_le_div_of_nonneg_right measureReal_le_one
    (b.positive_real y).le)).trans (hu y)

theorem ratio_measurable : Measurable (Function.uncurry b.ratio) := by
  apply measurable_from_prod_countable_left
  intro y
  have h := label_likelihood_measurable b.partition (fun i => (b.W i).real {y}) (b.ref.real {y})
  have he := (Complex.measurable_re.comp h).add (measurable_const (a:=(1:ℝ)))
  change Measurable fun x => b.ratio x y - 1 + 1 at he
  simp only [sub_add_cancel] at he
  exact he

def step (j : ℕ) (t : ℝ) (y : A) := if j ∈ O then b.ratio t y else 1

def factor (z : Scales × ℝ) (j : ℕ) := b.step O j (productPhase z.1 z.2 j)

set_option maxHeartbeats 500000 in
theorem factor_measurable (j : ℕ) :
    Measurable (fun z : (Scales × ℝ) × A => b.factor O z.1 j z.2) := by
  by_cases h : j ∈ O
  · simp only [factor,step,ite_eq_left h]
    have hx : Measurable fun z : (Scales × ℝ) × A => productPhase z.1.1 z.1.2 j := by
      unfold productPhase
      apply Measurable.mul (by fun_prop)
      exact Finset.measurable_fun_prod _ (fun i _ => by fun_prop)
    have hm := b.ratio_measurable.comp (hx.prodMk (show Measurable
      (fun z : (Scales × ℝ) × A => z.2) from measurable_snd))
    simpa only [Function.comp_def,Function.uncurry_apply_pair] using hm
  simp only [factor,step,ite_eq_right h]
  exact measurable_const

omit [MeasurableSingletonClass A] [Fintype A] in
theorem step_nonneg (j : ℕ) (t : ℝ) (y : A) : 0 ≤ b.step O j t y := by
  unfold step
  split
  · exact b.nonneg _ _
  · exact zero_le_one

variable (q : ℕ → Measure A) [∀ j, IsProbabilityMeasure (q j)]

def law (z : Scales × ℝ) (j : ℕ) :=
  if j ∈ O then b.row (productPhase z.1 z.2 j) else q j

instance law_prob (z : Scales × ℝ) (j : ℕ) : IsProbabilityMeasure (b.law O q z j) := by
  unfold law
  split <;> infer_instance

theorem step_mean (hq : ∀ j ∈ O, q j = b.ref) (j : ℕ) (t : ℝ) :
    ∫ y, b.step O j t y ∂q j = 1 := by
  by_cases h : j ∈ O
  · simp only [step,ite_eq_left h,hq j h]
    exact b.mean t
  simp [step,h]

omit [∀ j, IsProbabilityMeasure (q j)] in
theorem law_tilt (hq : ∀ j ∈ O, q j = b.ref) (z : Scales × ℝ) (j : ℕ) :
    b.law O q z j = (q j).withDensity (fun y => ENNReal.ofReal (b.factor O z j y)) := by
  by_cases h : j ∈ O
  · simp only [law,factor,step,ite_eq_left h,hq j h]
    exact (b.tilt _).symm
  simp [law,factor,step,h]

theorem law_measurable (hq : ∀ j ∈ O, q j = b.ref) :
    Measurable fun z => Measure.infinitePi (b.law O q z) :=
  channel_measurable q (b.law O q) (b.factor O) (b.factor_measurable O)
    (fun _ j y => b.step_nonneg O j _ y) (fun _ j => b.step_mean O q hq j _)
    (b.law_tilt O q hq)

end Rows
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

open scoped Classical
variable {I : Type*} [Fintype I] (b : Rows I A) (O : Set ℕ)
    (r : Resets) (H : ℝ)

structure MatchesRows : Prop where
  start : ∀ i, (c.D 0).s i = (sparseResets r).s i
  fee : ∀ i, ((c.D 0).block i).G = r.g (lastDate (sparseResets r) i+1)
  scale : ∀ i x, ((c.D 0).block i).V x = visibleSum (hiddenDates r) H x
  response : ∀ i x u j y, ((c.D 0).block i).L x u j y =
    b.step O j (location (hiddenDates r) H x u j) y

variable {c b O r H}

theorem MatchesRows.blind (h : c.MatchesRows b O r H) {η : Type*}
    (a : Report (p ((c.D 0).s 0)) η) : c.blind a := by
  intro i x v w _
  have hj : (c.D 0).s 0 ∈ hiddenDates r := ⟨0,(h.start 0).symm⟩
  constructor
  · rw [h.scale,h.scale,visible_report _ H hj,visible_report _ H hj]
  funext u j y
  rw [h.response,h.response,location_hidden _ hj,location_hidden _ hj]

theorem MatchesRows.actual (h : c.MatchesRows b O r H)
    (z : Scales × ℝ) (hx : goodPath H z.1) (i j : ℕ)
    (hj : j ∈ Icc ((c.D 0).s i) ((c.D 0).n i)) :
    ((c.D 0).block i).L z.1 ((c.D 0).coord i z.1 (c.enter z).2) j = b.factor O z j := by
  have he : (c.D 0).s = (sparseResets r).s := funext h.start
  have hp : 0 < (c.D 0).s 0 := by rw [he];exact (sparseResets r).first
  have hs : StrictMono (c.D 0).s := by rw [he];exact (sparseResets r).mono
  have hj' : hiddenDates r = Set.range (c.D 0).s := by rw [he];rfl
  funext y
  rw [h.response,hj']
  unfold enter
  rw [(c.D 0).location_physical hx hp hs z.2 i j hj]
  rfl

variable [MeasurableSingletonClass A] [Fintype A]

theorem MatchesRows.same (h : c.MatchesRows b O r H) (hq : ∀ j ∈ O, q j = b.ref)
    (z : Scales × ℝ) (hx : goodPath H z.1) (j : ℕ) (hj : (c.D 0).s 0 ≤ j) :
    b.law O q z j = (c.b 0).letters (c.enter z) j := by
  have ht := (c.b 0).ht j hj
  rw [b.law_tilt O q hq,Budget.letters,(c.b 0).signal_block _ j ht]
  change _ = (q j).withDensity (fun y => ENNReal.ofReal
    (((c.D 0).block _).L z.1 ((c.D 0).coord _ z.1 (c.enter z).2) j y))
  rw [h.actual z hx _ j ht]

end Restarts
end FilterChain
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
open scoped Classical
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Fintype I]
namespace Rows
open FilterChain ProbabilityTheory
variable (b : Rows I A) (O : Set ℕ)

variable (q : ℕ → Measure A) [∀ j, IsProbabilityMeasure (q j)]
    (hq : ∀ j ∈ O, q j = b.ref) (p : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (p j)]
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]

def experiment (hq : ∀ j ∈ O, q j = b.ref) :=
  (Measure.infinitePi p).prod μ₀ ⊗ₘ channelKernel (b.law O q) (b.law_measurable O q hq)

instance experiment_prob : IsProbabilityMeasure (b.experiment O q p μ₀ hq) := by
  unfold experiment
  infer_instance

theorem scales :
    MeasurePreserving (fun z => z.1.1) (b.experiment O q p μ₀ hq) (Measure.infinitePi p) := by
  have hf : MeasurePreserving Prod.fst (b.experiment O q p μ₀ hq)
      ((Measure.infinitePi p).prod μ₀) := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  exact measurePreserving_fst.comp hf

omit [∀ j, IsProbabilityMeasure (p j)] [IsProbabilityMeasure μ₀] in
theorem legal_output : ∀ᵐ z ∂b.experiment O q p μ₀ hq, z.2 ∈ legal q := by
  apply Measure.ae_compProd_of_ae_ae ((measurable_legal q).preimage measurable_snd)
  filter_upwards with z
  change ∀ᵐ y ∂Measure.infinitePi (b.law O q z), ∀ j, q j {y j} ≠ 0
  apply ae_all_iff.mpr
  intro j
  have ha : ∀ᵐ a ∂q j, q j {a} ≠ 0 := ae_iff_of_countable.mpr (fun _ h => h)
  have hb : ∀ᵐ a ∂b.law O q z j, q j {a} ≠ 0 := by
    rw [b.law_tilt O q hq]
    exact (withDensity_absolutelyContinuous _ _).ae_le ha
  exact (measurePreserving_eval_infinitePi (b.law O q z) j).quasiMeasurePreserving.ae hb

omit [∀ j, IsProbabilityMeasure (p j)] [IsProbabilityMeasure μ₀] in
theorem positive_output : ∀ᵐ z ∂b.experiment O q p μ₀ hq, ∀ j, 0 < b.factor O z.1 j (z.2 j) := by
  apply ae_all_iff.mpr
  intro j
  have hm : Measurable fun z : (Scales × ℝ) × Letters A => b.factor O z.1 j (z.2 j) := by
    have ht : Measurable fun z : (Scales × ℝ) × Letters A => (z.1,z.2 j) := by fun_prop
    have hp := (b.factor_measurable O j).comp ht
    simp only [Function.comp_def] at hp
    exact hp
  apply Measure.ae_compProd_of_ae_ae (measurableSet_lt measurable_const hm)
  filter_upwards with z
  have ha : ∀ᵐ a ∂b.law O q z j, 0 < b.factor O z j a := by
    apply ae_iff_of_countable.mpr
    intro y hy
    by_contra! hn
    rw [b.law_tilt O q hq,withDensity_apply _ (measurableSet_singleton _),
      lintegral_singleton,ENNReal.ofReal_of_nonpos hn,zero_mul] at hy
    exact hy rfl
  exact (measurePreserving_eval_infinitePi (b.law O q z) j).quasiMeasurePreserving.ae ha

end Rows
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

def safeSet := {z : (Scales × ℝ) × Letters A | ∀ᶠ k in atTop, (c.D 0).logSafe
    ((c.D 0).realized (z.1.1,z.2) z.1.2) k ((c.D 0).n k)
    (z.1.1,z.2) ((c.D 0).coord k z.1.1 z.1.2)}

theorem after_start (k j : ℕ) (h : (c.D 0).s k ≤ j) : (c.D 0).s 0 ≤ j := by
  cases k with
  | zero => exact h
  | succ k => exact ((c.D 0).block 0).hsn.trans (((c.D 0).block_before
      (Nat.succ_pos k)).le.trans h)

theorem safe_suffix (z : Scales × ℝ) (y y' : Letters A)
    (h : ∀ j ≥ (c.D 0).s 0, y j = y' j) :
    ((z,y) ∈ c.safeSet ↔ (z,y') ∈ c.safeSet) := by
  have he (k j : ℕ) :
      (∑ a ∈ Icc ((c.D 0).s k) j, log (((c.D 0).block k).L z.1
        ((c.D 0).coord k z.1 z.2) a (y a))) =
      (∑ a ∈ Icc ((c.D 0).s k) j, log (((c.D 0).block k).L z.1
        ((c.D 0).coord k z.1 z.2) a (y' a))) := by
    apply sum_congr rfl
    intro a ha
    rw [h a (c.after_start k a (mem_Icc.mp ha).1)]
  have hr : (c.D 0).realized (z.1,y) z.2 = (c.D 0).realized (z.1,y') z.2 := by
    funext k
    simp only [realized,he]
  simp only [safeSet,Set.mem_ofPred_eq,logSafe,hr,he]

def push (z : (Scales × ℝ) × Letters A) := (c.enter z.1,z.2)

theorem push_measurable : Measurable c.push :=
  (c.enter_measurable.comp measurable_fst).prodMk measurable_snd

variable [Countable A] [MeasurableSingletonClass A] (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]

theorem push_event (D : Scales × ℝ → ℕ → Measure A) [∀ z j, IsProbabilityMeasure (D z j)]
    (hD : Measurable fun z => Measure.infinitePi (D z))
    (ha : ∀ᵐ z ∂(Measure.infinitePi p).prod μ₀,
      ∀ j ≥ (c.D 0).s 0, D z j = (c.b 0).letters (c.enter z) j)
    {E : Set ((Scales × ℝ) × Letters A)} (he : MeasurableSet E)
    (hs : ∀ z y y', (∀ j ≥ (c.D 0).s 0, y j = y' j) → ((z,y) ∈ E ↔ (z,y') ∈ E)) :
    c.raw μ₀ E =
      ((Measure.infinitePi p).prod μ₀ ⊗ₘ channelKernel D hD) (c.push ⁻¹' E) := by
  let _ := (c.b 0).letters_prob (c.calibrated 0)
  have hm := channel_measurable q (c.b 0).letters (c.b 0).signal
    (c.b 0).signal_measurable (c.b 0).signal_nonneg
    ((c.b 0).signal_mean (c.calibrated 0)) (fun _ _ => rfl)
  let H := Function.uncurry (eventTest (c.b 0).letters E)
  have hH : Measurable H := eventTest_measurable _ hm E he
  have ht : (c.raw μ₀).real E = ∫ z, H z ∂c.prior μ₀ :=
    channel_event _ (c.b 0).letters hm _ he
  rw [prior,integral_map c.enter_measurable.aemeasurable hH.aestronglyMeasurable] at ht
  let P := (Measure.infinitePi p).prod μ₀ ⊗ₘ channelKernel D hD
  have h : (c.raw μ₀).real E = P.real (c.push ⁻¹' E) := by
    rw [ht,channel_event _ D hD _ (he.preimage c.push_measurable)]
    apply integral_congr_ae
    filter_upwards [ha] with z hz
    exact (suffix_same_real _ _ _ hz {y | (c.enter z,y) ∈ E}
      (he.preimage measurable_prodMk_left) (hs (c.enter z))).symm
  rw [← ENNReal.ofReal_toReal (measure_ne_top (c.raw μ₀) E),
    ← ENNReal.ofReal_toReal (measure_ne_top P (c.push ⁻¹' E))]
  exact congrArg ENNReal.ofReal h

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

open scoped Classical
variable {I : Type*} [Fintype I] (b : Rows I A) (O : Set ℕ)
    (r : Resets) (H : ℝ)

open Filter
open scoped Topology
variable [MeasurableSingletonClass A] [Fintype A]
variable {c b O r H}
variable (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]

theorem MatchesRows.agree (h : c.MatchesRows b O r H)
    (hq : ∀ j ∈ O, q j = b.ref) (hx : ∀ᵐ x ∂Measure.infinitePi p, goodPath H x)
    {E : Set ((Scales × ℝ) × Letters A)} (he : MeasurableSet E)
    (hs : ∀ z y y', (∀ j ≥ (c.D 0).s 0, y j = y' j) → ((z,y) ∈ E ↔ (z,y') ∈ E)) :
    c.raw μ₀ E = b.experiment O q p μ₀ hq (c.push ⁻¹' E) := by
  apply c.push_event μ₀ (b.law O q) (b.law_measurable O q hq) _ he hs
  have hf : MeasurePreserving Prod.fst ((Measure.infinitePi p).prod μ₀) (Measure.infinitePi p) :=
    measurePreserving_fst
  filter_upwards [hf.quasiMeasurePreserving.ae hx] with z hz
  exact h.same hq z hz

theorem MatchesRows.transfer_safe (h : c.MatchesRows b O r H)
    (hq : ∀ j ∈ O, q j = b.ref) (hx : ∀ᵐ x ∂Measure.infinitePi p, goodPath H x)
    {η : Type*} (a : Report (p ((c.D 0).s 0)) η)
    (hinit : ∀ x, (c.a 0).g x = a.smooth μ₀ x)
    (hs : ∀ᵐ z ∂b.experiment O q p μ₀ hq, c.push z ∈ c.safeSet) :
    c.SafeEventually := by
  apply c.first_ae a μ₀ (h.blind a) hinit c.safe_meas (c.first_safe a (h.blind a))
  rw [ae_iff]
  change c.raw μ₀ (c.safeSetᶜ) = 0
  rw [h.agree μ₀ hq hx (E:=c.safeSetᶜ) c.safe_meas.compl (fun z y y' hy => not_congr (c.safe_suffix z y y' hy))]
  exact ae_iff.mp hs

variable {B : Type*} [MeasurableSpace B]

theorem MatchesRows.identity (h : c.MatchesRows b O r H)
    (hq : ∀ j ∈ O, q j = b.ref) (hx : ∀ᵐ x ∂Measure.infinitePi p, goodPath H x)
    {η : Type*} (a : Report (p ((c.D 0).s 0)) η)
    (hinit : ∀ x, (c.a 0).g x = a.smooth μ₀ x)
    (f : Scales → B) (hf : Measurable f)
    (ha : ∀ x v w, a.readout.g v = a.readout.g w →
      f (Function.update x ((c.D 0).s 0) v) = f (Function.update x ((c.D 0).s 0) w)) :
    ((b.experiment O q p μ₀ hq).map (projected f)).map (sideDrop ((c.D 0).s 0)) =
      ((c.law 0).map (projected f)).map (sideDrop ((c.D 0).s 0)) := by
  let k := (c.D 0).s 0
  have hp : Measurable (projected (A:=A) f) :=
    (hf.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have hd := (measurable_sideDrop k).comp hp
  rw [c.first_project a μ₀ (h.blind a) hinit f hf ha,
    Measure.map_map (measurable_sideDrop _) hp,Measure.map_map (measurable_sideDrop _) hp]
  ext E he
  rw [Measure.map_apply hd he, Measure.map_apply hd he]
  symm
  refine (h.agree μ₀ hq hx (he.preimage hd) ?_).trans rfl
  intro z y y' hy
  have heq : dropLetters k y = dropLetters k y' :=
    funext fun i => hy (k+i) (Nat.le_add_right _ _)
  simp only [Set.mem_preimage,Function.comp_apply,projected,sideDrop,heq]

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

open scoped Classical
variable {I : Type*} [Fintype I] (b : Rows I A) (O : Set ℕ)
    (r : Resets) (H : ℝ)

open Filter
open scoped Topology
variable [MeasurableSingletonClass A] [Fintype A]
variable {c b O r H}
variable (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]

variable {B : Type*} [MeasurableSpace B]
variable {η : Type*} (a : Report (p ((c.D 0).s 0)) η)

variable [Nonempty A]

theorem MatchesRows.physical_ac (h : c.MatchesRows b O r H)
    (hq : ∀ j ∈ O, q j = b.ref) (hx : ∀ᵐ x ∂Measure.infinitePi p, goodPath H x)
    (hinit : ∀ x, (c.a 0).g x = a.smooth μ₀ x)
    {M₀ : ℝ} (hm₀ : 0 ≤ M₀) (ht : c.StartsBounded M₀)
    (hv : ∀ᵐ w ∂recordLaw p q, ∀ᶠ m in atTop, (c.date m:ℝ)^(1/3:ℝ) ≤ c.visibleScale m w)
    (hs : ∀ᵐ z ∂b.experiment O q p μ₀ hq, c.push z ∈ c.safeSet)
    (ν : Measure B) [IsProbabilityMeasure ν]
    (f : Scales → B) (hf : MeasurePreserving f (Measure.infinitePi p) ν)
    (hr : ∀ m, (c.R m).Side f)
    (ha : ∀ x v w, a.readout.g v = a.readout.g w →
      f (Function.update x ((c.D 0).s 0) v) = f (Function.update x ((c.D 0).s 0) w)) :
    (b.experiment O q p μ₀ hq).map (projected f) ≪ ν.prod (Measure.infinitePi q) ∧
    ∃ Q : Kernel B (Letters A), IsMarkovKernel Q ∧
      ν ⊗ₘ Q = (b.experiment O q p μ₀ hq).map (projected f) ∧
      ∀ᵐ v ∂ν, conditionalConclusion q (Q v) := by
  let T := (b.experiment O q p μ₀ hq).map (projected f)
  have hp : Measurable (projected (A:=A) f) :=
    (hf.measurable.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have hT : T.fst = ν := by
    unfold T
    rw [Measure.fst,Measure.map_map measurable_fst hp]
    exact (hf.comp (b.scales O q hq p μ₀)).map_eq
  have hQ : ν ⊗ₘ T.condKernel = T :=
    (congrArg (fun m => m ⊗ₘ T.condKernel) hT.symm).trans (Measure.disintegrate T _)
  have he := h.identity μ₀ hq hx a hinit f hf.measurable ha
  have hl : ∀ᵐ z ∂T, z.2 ∈ legal q := by
    apply (ae_map_iff hp.aemeasurable ((measurable_legal q).preimage measurable_snd)).mpr
    exact b.legal_output O q hq p μ₀
  obtain ⟨hdom,hcond⟩ := c.suffix_absolute_continuity hm₀ ht hv
    (h.transfer_safe μ₀ hq hx a hinit hs) ν T.condKernel f hf hr ((c.D 0).s 0)
    (by rw [hQ];exact hl) (by rw [hQ];exact he)
  refine ⟨show T ≪ _ by rw [← hQ]; exact hdom,T.condKernel,inferInstance,hQ,?_⟩
  filter_upwards [hcond] with v hd
  exact ⟨hd.1,hd.2,ac_suffix_variation q _ hd.1⟩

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

open scoped Classical
variable {I : Type*} [Fintype I] (b : Rows I A) (O : Set ℕ)
    (r : Resets) (H : ℝ)

open Filter
open scoped Topology
variable [MeasurableSingletonClass A] [Fintype A]
variable {c b O r H}
variable (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (Z : Ω → (Scales × ℝ) × Letters A)

def readingLog (b : Rows I A) (O : Set ℕ) (L' : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :=
  if j ∈ O then log (b.ratio (productPhase (Z ω).1.1 (Z ω).1.2 j) ((Z ω).2 j)) else L' j ω

def scaleLog (j : ℕ) (ω : Ω) := log ((Z ω).1.1 j)

omit [MeasurableSpace Ω] [MeasurableSingletonClass A] [Fintype A] in
theorem MatchesRows.align (h : c.MatchesRows b O r H)
    (L' : ℕ → Ω → ℝ) (ω : Ω) (hx : goodPath H (Z ω).1.1) :
    (c.D 0).Aligns (sparseResets r) 0 ((Z ω).1.1,(Z ω).2) (c.enter (Z ω).1).2
      (maskedSum (readingLog Z b O L') O ω) (visibleSum (hiddenDates r) H (Z ω).1.1) := by
  apply (c.D 0).align_letters (sparseResets r) 0 _ _ (readingLog Z b O L') O ω
  · simpa only [Nat.zero_add] using h.start
  · simp only [Nat.zero_add]
    exact h.fee
  · exact fun i j _ => congrFun (h.scale i _) j
  intro i j hj
  rw [h.actual (Z ω).1 hx i j hj]
  by_cases hobs : j ∈ O
  · simp [readingLog,Rows.factor,Rows.step,hobs]
  simp [Rows.factor,Rows.step,hobs]

theorem path_support (H : ℝ) (h : ∀ j : ℕ, 1 ≤ j → ∀ᵐ x ∂p j, 0 < x ∧ |log x| ≤ H) :
    ∀ᵐ x ∂Measure.infinitePi p, goodPath H x := by
  apply ae_all_iff.mpr
  intro j
  by_cases hj : 1 ≤ j
  · filter_upwards [(measurePreserving_eval_infinitePi p j).quasiMeasurePreserving.ae (h j hj)]
      with x hx _ using hx
  exact ae_of_all _ fun _ h' => (hj h').elim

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

open scoped Classical
variable {I : Type*} [Fintype I] (b : Rows I A) (O : Set ℕ)
    (r : Resets) (H : ℝ)

open Filter
open scoped Topology
variable [MeasurableSingletonClass A] [Fintype A]
variable {c b O r H}
variable (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (Z : Ω → (Scales × ℝ) × Letters A)

theorem MatchesRows.cap_inputs (h : c.MatchesRows b O r H)
    (hq : ∀ j ∈ O, q j = b.ref) (hx : ∀ᵐ x ∂Measure.infinitePi p, goodPath H x)
    (hz : MeasurePreserving Z μ (b.experiment O q p μ₀ hq))
    (L' : ℕ → Ω → ℝ) {χ : ℝ} (hχ : 0 < χ)
    (hs : ∀ᵐ ω ∂μ, safePrefixes (sparseResets r) (maskedSum (readingLog Z b O L') O ω)
      (visibleSum (hiddenDates r) H (Z ω).1.1))
    (hv : ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ =>
      visibleSum (hiddenDates r) H (Z ω).1.1 t/(t:ℝ)) atTop (𝓝 χ)) :
    (∀ᵐ z ∂b.experiment O q p μ₀ hq, c.push z ∈ c.safeSet) ∧
      ∀ᵐ w ∂recordLaw p q, ∀ᶠ m in atTop, (c.date m:ℝ)^(1/3:ℝ) ≤ c.visibleScale m w := by
  have hf := (b.scales O q hq p μ₀).comp hz
  constructor
  · rw [← hz.map_eq]
    have hn : MeasurableSet {z | c.push z ∈ c.safeSet} := c.safe_meas.preimage c.push_measurable
    apply (ae_map_iff hz.measurable.aemeasurable hn).mpr
    filter_upwards [hf.quasiMeasurePreserving.ae hx,hs] with ω hω hs'
    exact (h.align Z L' ω hω).safe hs'
  have hw : MeasurePreserving Prod.fst (recordLaw p q) (Measure.infinitePi p) :=
    measurePreserving_fst
  suffices h : ∀ᵐ x ∂Measure.infinitePi p, ∀ᶠ m in atTop,
      (c.date m:ℝ)^(1/3:ℝ) ≤ ((c.D 0).block m).V x (c.date m) from
    hw.quasiMeasurePreserving.ae h
  rw [← hf.map_eq]
  apply (ae_map_iff hf.measurable.aemeasurable c.grows_meas).mpr
  filter_upwards [hv] with ω hω
  filter_upwards [c.dates_grow.2.eventually (grows_cubic hχ hω)] with m hm
  rw [h.scale]
  exact hm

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

open scoped Classical
variable {I : Type*} [Fintype I] (b : Rows I A) (O : Set ℕ)
    (r : Resets) (H : ℝ)

open Filter
open scoped Topology
variable [MeasurableSingletonClass A] [Fintype A]
variable {c b O r H}
variable (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (Z : Ω → (Scales × ℝ) × Letters A)

variable {B : Type*} [MeasurableSpace B]
variable {η : Type*} (a : Report (p ((c.D 0).s 0)) η)
variable [Nonempty A]

/-- Convergence of the masked Gaussian mass implies the conditional conclusions
for the physical product channel, starting with its actual first letter. -/
theorem MatchesRows.convergence (h : c.MatchesRows b O r H)
    (hq : ∀ j ∈ O, q j = b.ref)
    (hp : ∀ j : ℕ, 1 ≤ j → ∀ᵐ x ∂p j, 0 < x ∧ |log x| ≤ H) (hh : 0 ≤ H)
    (hz : MeasurePreserving Z μ (b.experiment O q p μ₀ hq))
    {X : ℕ → Ω → ℝ} (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (m v χ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (L' U' : ℕ → Ω → ℝ) (E : ℕ → Set Ω)
    (hs : Summable fun j => μ.real (E j))
    (hL : ∀ j : ℕ, 1 ≤ j → j ∈ O → ∀ ω ∉ E j,
      log (b.ratio (productPhase (Z ω).1.1 (Z ω).1.2 j) ((Z ω).2 j)) = L' j ω)
    (hU : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, |log ((Z ω).1.1 j) - U' j ω| ≤ 1/(j:ℝ)^2)
    (hc : EndpointCoupling μ X L' O 0 m (√v))
    (hg : EndpointCoupling μ X U' Set.univ 1 χ σ)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hupper : ∀ y, log (1/b.ref.real {y}) ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hχ : γ < χ) (hg' : ∀ j : ℕ, r.g j ≤ γ*j)
    (hsum : Summable (maskedMass r O m v χ σ))
    (hinit : ∀ x, (c.a 0).g x = a.smooth μ₀ x)
    {M₀ : ℝ} (hm₀ : 0 ≤ M₀) (ht : c.StartsBounded M₀)
    (ν : Measure B) [IsProbabilityMeasure ν]
    (f : Scales → B) (hf : MeasurePreserving f (Measure.infinitePi p) ν)
    (hr : ∀ m, (c.R m).Side f)
    (ha : ∀ x v w, a.readout.g v = a.readout.g w →
      f (Function.update x ((c.D 0).s 0) v) = f (Function.update x ((c.D 0).s 0) w)) :
    (b.experiment O q p μ₀ hq).map (projected f) ≪ ν.prod (Measure.infinitePi q) ∧
    ∃ Q : Kernel B (Letters A), IsMarkovKernel Q ∧
      ν ⊗ₘ Q = (b.experiment O q p μ₀ hq).map (projected f) ∧
      ∀ᵐ v ∂ν, conditionalConclusion q (Q v) := by
  have hx := path_support H hp
  let V := fun ω => visibleSum (hiddenDates r) H (Z ω).1.1
  have hV : ∀ᵐ ω ∂μ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ t, |V ω t-maskedSum (scaleLog Z) Set.univ ω t| ≤ D*log (2+(t:ℝ)) := by
    filter_upwards [((b.scales O q hq p μ₀).comp hz).quasiMeasurePreserving.ae hx] with ω hw
    exact visible_error (scaleLog Z) ω _ (hiddenDates r) hh (sparse_rate_pos r).le
      (sparse_date_count r) (fun j hj => (hw j hj).2) (fun _ _ _ => rfl)
  have hL' : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, readingLog Z b O L' j ω = L' j ω := by
    intro j hj ω he
    by_cases ho : j ∈ O
    · rw [readingLog,ite_eq_left ho,hL j hj ho ω he]
    rw [readingLog,ite_eq_right ho]
  have hu : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → j ∈ O → readingLog Z b O L' j ω ≤ M := by
    filter_upwards with ω j _ hj
    rw [readingLog,ite_eq_left hj]
    exact b.log_upper hM hupper _ _
  have htest := copied_filter_and_tickets hm hi hl (sparseResets r) O m v χ hσ
    (readingLog Z b O L') L' (scaleLog Z) U' E hs hL' hU hc hg hγ hM hd hχ hg' hu
  have hs' : ∀ᵐ ω ∂μ, safePrefixes (sparseResets r)
      (maskedSum (readingLog Z b O L') O ω) (V ω) := by
    filter_upwards [htest,hV] with ω hω h'
    exact hω.1 ((thinning_iff r O m v χ σ).mpr hsum) (V ω) h'
  obtain ⟨hcap,hvis⟩ := h.cap_inputs μ₀ Z hq hx hz L' (hγ.trans_lt hχ) hs' (by
    filter_upwards [visible_copy_scale (scaleLog Z) U' E hs hU hg,hV] with ω hω h'
    obtain ⟨D,hD,hV'⟩ := h'
    exact visible_scale hω hD hV')
  exact h.physical_ac μ₀ a hq hx hinit hm₀ ht hvis hcap ν f hf hr ha

end Restarts
end FilterChain
end Irregular
end

#print axioms Irregular.FilterChain.visible_succ
#print axioms Irregular.FilterChain.prod_phase_exp
#print axioms Irregular.FilterChain.hidden_next
#print axioms Irregular.FilterChain.split_log
#print axioms Irregular.FilterChain.location_eq
#print axioms Irregular.FilterChain.location_hidden
#print axioms Irregular.FilterChain.location_physical
#print axioms Irregular.Rows.positive_real
#print axioms Irregular.Rows.nonneg
#print axioms Irregular.Rows.tilt
#print axioms Irregular.Rows.mean
#print axioms Irregular.Rows.log_upper
#print axioms Irregular.Rows.ratio_measurable
#print axioms Irregular.Rows.factor_measurable
#print axioms Irregular.Rows.step_nonneg
#print axioms Irregular.Rows.step_mean
#print axioms Irregular.Rows.law_tilt
#print axioms Irregular.Rows.law_measurable
#print axioms Irregular.FilterChain.Restarts.MatchesRows.blind
#print axioms Irregular.FilterChain.Restarts.MatchesRows.actual
#print axioms Irregular.FilterChain.Restarts.MatchesRows.same
#print axioms Irregular.Rows.scales
#print axioms Irregular.Rows.legal_output
#print axioms Irregular.Rows.positive_output
#print axioms Irregular.FilterChain.Restarts.after_start
#print axioms Irregular.FilterChain.Restarts.safe_suffix
#print axioms Irregular.FilterChain.Restarts.push_measurable
#print axioms Irregular.FilterChain.Restarts.push_event
#print axioms Irregular.FilterChain.Restarts.MatchesRows.agree
#print axioms Irregular.FilterChain.Restarts.MatchesRows.transfer_safe
#print axioms Irregular.FilterChain.Restarts.MatchesRows.identity
#print axioms Irregular.FilterChain.Restarts.MatchesRows.physical_ac
#print axioms Irregular.FilterChain.Restarts.MatchesRows.align
#print axioms Irregular.FilterChain.Restarts.path_support
#print axioms Irregular.FilterChain.Restarts.MatchesRows.cap_inputs
#print axioms Irregular.FilterChain.Restarts.MatchesRows.convergence
