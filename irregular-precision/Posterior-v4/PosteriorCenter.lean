import PosteriorSeries
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]

theorem dominated_center {F : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (F n))
    {d : ℕ → ℝ} {L W : Ω → ℝ} (hw : Integrable W Q)
    (hb : ∀ᵐ x ∂Q, ∀ n, |F n x-d n| ≤ W x)
    (hl : ∀ᵐ x ∂Q, Tendsto (fun n => F n x-d n) atTop (𝓝 (L x))) :
    ∀ᵐ x ∂Q, Tendsto (fun n => F n x - ∫ z, F n z ∂Q) atTop (𝓝 (L x - ∫ z, L z ∂Q)) := by
  let G := fun n x => F n x-d n
  have hg (n : ℕ) : Measurable (G n) := (hm n).sub measurable_const
  have ha (n : ℕ) : ∀ᵐ x ∂Q, ‖G n x‖ ≤ W x := hb.mono fun x hx => by rw [Real.norm_eq_abs];exact hx n
  have hi (n : ℕ) : Integrable (F n) Q := by
    have hi' := hw.mono' (hg n).aestronglyMeasurable (ha n)
    have he : F n = fun x => G n x + d n := funext fun x => (sub_add_cancel _ _).symm
    rw [he]
    exact hi'.add (integrable_const _)
  have ht : Tendsto (fun n => ∫ z, G n z ∂Q) atTop (𝓝 (∫ z, L z ∂Q)) :=
    tendsto_integral_of_dominated_convergence W (fun n => (hg n).aestronglyMeasurable) hw ha hl
  filter_upwards [hl] with x hx
  refine (hx.sub ht).congr' (Eventually.of_forall fun n => ?_)
  unfold G
  rw [integral_sub (hi n) (integrable_const _),integral_const,probReal_univ,one_smul]
  ring

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology

variable {D : Type*} [MeasurableSpace D] [MeasurableEq D]
    {ν : Measure D} [IsProbabilityMeasure ν]
    {J : Kernel D Scales} [IsMarkovKernel J]
    {Q : Measure Scales} [IsProbabilityMeasure Q] {R : Scales → D}


def centerAt (P : Measure Scales) (n : ℕ) := ∫ x, total x n ∂P

omit [IsProbabilityMeasure Q] in
theorem reported_center (hr : Measurable R)
    (hj : ν ⊗ₘ J = Q.map (fun x => (R x,x)))
    {d : D → ℕ → ℝ} {L W : Scales → ℝ} (hm : Measurable L) (hw : Integrable W Q)
    (hb : ∀ᵐ x ∂Q, ∀ n, |total x n-d (R x) n| ≤ W x)
    (hl : ∀ᵐ x ∂Q, centered (d (R x)) L x) :
    ∀ᵐ w ∂ν, ∃ f : Scales → ℝ, Measurable f ∧ ∀ᵐ x ∂J w, centered (centerAt (J w)) f x := by
  have hg : Measurable (fun x => (R x,x)) := hr.prodMk measurable_id
  have hf : MeasurePreserving Prod.snd (ν ⊗ₘ J) Q := by
    refine ⟨measurable_snd,?_⟩
    rw [hj,Measure.map_map measurable_snd hg]
    exact Measure.map_id
  have hk : ∀ᵐ z ∂ν ⊗ₘ J, R z.2 = z.1 := by
    rw [hj,ae_map_iff hg.aemeasurable (measurableSet_eq_fun
      (show Measurable (fun z : D × Scales => R z.2) from hr.comp measurable_snd) measurable_fst)]
    exact ae_of_all _ fun _ => rfl
  have ht := hf.integrable_comp_of_integrable hw
  have hi := ((Measure.integrable_compProd_iff ht.aestronglyMeasurable).mp ht).1
  have hq := Measure.ae_ae_of_ae_compProd (hk.and (hf.quasiMeasurePreserving.ae (hb.and hl)))
  filter_upwards [hi,hq] with w hw' hh
  have h : ∀ᵐ x ∂J w, (∀ n, |total x n-d w n| ≤ W x) ∧ centered (d w) L x := by
    filter_upwards [hh] with x hx
    have hx' : R x = w := hx.1
    rw [← hx']
    exact hx.2
  have hm' (n : ℕ) : Measurable (fun x => total x n) :=
    Finset.measurable_fun_sum _ (fun i _ => measurable_log.comp (measurable_pi_apply i))
  refine ⟨fun x => L x - ∫ z, L z ∂J w,hm.sub measurable_const,?_⟩
  exact dominated_center (J w) hm' (d:=d w) (L:=L) (W:=W) hw'
    (h.mono fun _ a => a.1) (h.mono fun _ a => a.2)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Scales}
    {Q : Measure Scales}

theorem projected_control (hx : MeasurePreserving X P Q)
    {Y : ℕ → Scales → ℝ} (hm : ∀ n, Measurable (Y n))
    {W : Ω → ℝ} (hw : Integrable W P)
    (hh : ∀ᵐ z ∂P, (∀ n, |Y n (X z)| ≤ W z) ∧
      ∃ a : ℝ, Tendsto (fun n => Y n (X z)) atTop (𝓝 a)) :
    ∃ V L : Scales → ℝ, Integrable V Q ∧ Measurable L ∧
      ∀ᵐ x ∂Q, (∀ n, |Y n x| ≤ V x) ∧ Tendsto (fun n => Y n x) atTop (𝓝 (L x)) := by
  let V := fun x => ⨆ n, |Y n x|
  let L := fun x => limsup (fun n => Y n x) atTop
  have hv : Measurable V := Measurable.iSup fun n => continuous_abs.measurable.comp (hm n)
  have hl : Measurable L := Measurable.limsup hm
  have hbd (z : Ω) (h : ∀ n, |Y n (X z)| ≤ W z) (n : ℕ) : |Y n (X z)| ≤ V (X z) :=
    le_ciSup (f:=fun k => |Y k (X z)|) ⟨W z, by rintro _ ⟨k,rfl⟩;exact h k⟩ n
  refine ⟨V,L,?_,hl,?_⟩
  · apply (hx.integrable_comp hv.aestronglyMeasurable).mp
    refine hw.mono' (hv.comp hx.measurable).aestronglyMeasurable ?_
    filter_upwards [hh] with z h
    have h0 := (abs_nonneg _).trans (hbd z h.1 0)
    change ‖V (X z)‖ ≤ W z
    rw [Real.norm_eq_abs,abs_of_nonneg h0]
    exact ciSup_le h.1
  rw [← hx.map_eq]
  apply push_ae hx.measurable
  filter_upwards [hh] with z hz
  obtain ⟨a,ha⟩ := hz.2
  refine ⟨hbd z hz.1,?_⟩
  unfold L
  rw [ha.limsup_eq]
  exact ha

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open scoped Topology
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ m} {X : ℕ → Ω → ℝ}

def roof (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => 0 ⊔ Y 0
  | n+1 => roof Y n ⊔ Y (n+1)

omit m in
theorem roof_ge (n : ℕ) (x : Ω) : 0 ≤ roof X n x ∧ X n x ≤ roof X n x := by
  induction n with
  | zero => exact ⟨le_sup_left,le_sup_right⟩
  | succ n ih => exact ⟨ih.1.trans le_sup_left,le_sup_right⟩

omit [IsProbabilityMeasure μ] in
theorem roof_adapted (hx : Martingale X F μ) (n : ℕ) : StronglyMeasurable[F n] (roof X n) := by
  induction n with
  | zero =>
    let : MeasurableSpace Ω := F 0
    exact stronglyMeasurable_const.sup (hx.stronglyAdapted 0)
  | succ n ih =>
    let : MeasurableSpace Ω := F (n+1)
    exact (ih.mono (F.mono (Nat.le_succ _))).sup (hx.stronglyAdapted _)

theorem roof_two (hi : ∀ i, MemLp (X i) 2 μ) (n : ℕ) : MemLp (roof X n) 2 μ := by
  induction n with
  | zero => exact (memLp_const (0:ℝ)).sup (hi 0)
  | succ n ih => exact ih.sup (hi _)

theorem roof_pull (hx : Martingale X F μ) (hi : ∀ i, MemLp (X i) 2 μ) (n : ℕ) :
    (∫ x, roof X n x * X (n+1) x ∂μ) = ∫ x, roof X n x * X n x ∂μ := by
  have h := condExp_mul_of_stronglyMeasurable_left (roof_adapted hx n)
    ((roof_two hi n).integrable_mul (hi (n+1))) (hx.integrable (n+1))
  refine (integral_condExp (F.le n) (f:=roof X n * X (n+1)) (μ:=μ)).symm.trans (integral_congr_ae ?_)
  exact h.trans ((EventuallyEq.refl _ (roof X n)).mul (hx.condExp_ae_eq (Nat.le_succ n)))

theorem roof_step (u x : ℝ) :
    max u x ^ 2 - 2 * (max u x * x) ≤ u ^ 2 - 2 * (u*x) := by
  rcases le_total u x with h|h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (x-u)]
  rw [max_eq_left h]

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open scoped Topology
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ m} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem square_diff {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, u x ^ 2 - 2*(u x * v x) ∂μ) =
      (∫ x, u x ^ 2 ∂μ) - 2*(∫ x, u x * v x ∂μ) := by
  rw [integral_sub hu.integrable_sq (show Integrable (fun x => 2*(u x * v x)) μ from (hu.integrable_mul hv).const_mul 2),integral_const_mul]

theorem roof_energy (hx : Martingale X F μ) (hi : ∀ i, MemLp (X i) 2 μ) (n : ℕ) :
    (∫ x, roof X n x ^ 2 ∂μ) ≤ 2 * ∫ x, roof X n x * X n x ∂μ := by
  induction n with
  | zero =>
    rw [← sub_nonpos,← square_diff (roof_two hi _) (hi _)]
    refine integral_nonpos fun x => ?_
    exact (roof_step 0 (X 0 x)).trans (by simp)
  | succ n ih =>
    have h := integral_mono
      ((roof_two hi (n+1)).integrable_sq.sub (((roof_two hi (n+1)).integrable_mul (hi (n+1))).const_mul 2))
      ((roof_two hi n).integrable_sq.sub (((roof_two hi n).integrable_mul (hi (n+1))).const_mul 2))
      (fun x => roof_step (roof X n x) (X (n+1) x))
    change (∫ x, roof X (n+1) x ^ 2 - 2*(roof X (n+1) x * X (n+1) x) ∂μ) ≤
      (∫ x, roof X n x ^ 2 - 2*(roof X n x * X (n+1) x) ∂μ) at h
    rw [square_diff (roof_two hi _) (hi _),square_diff (roof_two hi _) (hi _),roof_pull hx hi] at h
    linarith

theorem roof_bound (hx : Martingale X F μ) (hi : ∀ i, MemLp (X i) 2 μ) (n : ℕ) :
    (∫ x, roof X n x ^ 2 ∂μ) ≤ 4 * ∫ x, X n x ^ 2 ∂μ := by
  have h : (∫ x, 4*(roof X n x * X n x) ∂μ) ≤ ∫ x, roof X n x ^ 2 + 4 * X n x ^ 2 ∂μ := by
    refine integral_mono (((roof_two hi n).integrable_mul (hi n)).const_mul 4)
      ((roof_two hi n).integrable_sq.add ((hi n).integrable_sq.const_mul 4)) fun x => ?_
    change 4*(roof X n x * X n x) ≤ roof X n x ^ 2 + 4 * X n x ^ 2
    nlinarith [sq_nonneg (roof X n x - 2*X n x)]
  rw [integral_const_mul,integral_add (roof_two hi n).integrable_sq
    ((hi n).integrable_sq.const_mul 4),integral_const_mul] at h
  linarith [roof_energy hx hi n]

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open scoped Topology
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ m} {X : ℕ → Ω → ℝ}

theorem upper_envelope (hx : Martingale X F μ) (hi : ∀ i, MemLp (X i) 2 μ)
    {C : ℝ} (hc : ∀ n, ∫ x, X n x ^ 2 ∂μ ≤ C) :
    ∃ W : Ω → ℝ, Measurable W ∧ Integrable W μ ∧ ∀ᵐ x ∂μ, ∀ n, X n x ≤ W x := by
  let Z := fun n x => ENNReal.ofReal (roof X n x)
  let V := fun x => ⨆ n, Z n x
  have hm (n : ℕ) : Measurable (Z n) :=
    ((roof_adapted hx n).measurable.mono (F.le n) le_rfl).ennreal_ofReal
  have hv : Measurable V := Measurable.iSup hm
  have hmono : Monotone Z := monotone_nat_of_le_succ fun n x => ENNReal.ofReal_le_ofReal
    (show roof X n x ≤ roof X (n+1) x from le_sup_left)
  have hb : (∫⁻ x, V x ∂μ) ≠ ∞ := by
    unfold V
    rw [lintegral_iSup hm hmono]
    refine ne_of_lt (lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r:=1+4*C)))
    have ht := (roof_two hi n).integrable one_le_two
    have ha : 0 ≤ᵐ[μ] roof X n := ae_of_all _ fun x => (roof_ge n x).1
    unfold Z
    rw [← ofReal_integral_eq_lintegral_ofReal ht ha]
    apply ENNReal.ofReal_le_ofReal
    have he : (∫ x, roof X n x ∂μ) ≤ ∫ x, (1:ℝ) + roof X n x ^ 2 ∂μ := by
      refine integral_mono ht ((integrable_const _).add (roof_two hi n).integrable_sq) fun x => ?_
      change roof X n x ≤ 1 + roof X n x ^ 2
      nlinarith [sq_nonneg (roof X n x - 1)]
    rw [integral_add (integrable_const _) (roof_two hi n).integrable_sq,integral_const,
      probReal_univ,one_smul] at he
    linarith [roof_bound hx hi n, hc n]
  refine ⟨fun x => (V x).toReal,hv.ennreal_toReal,integrable_toReal_of_lintegral_ne_top hv.aemeasurable hb,?_⟩
  filter_upwards [ae_lt_top hv hb] with x h n
  refine (roof_ge n x).2.trans ?_
  have ht := ENNReal.toReal_mono h.ne (show Z n x ≤ V x from le_iSup (fun k => Z k x) n)
  rwa [show Z n x = ENNReal.ofReal (roof X n x) from rfl,ENNReal.toReal_ofReal (roof_ge n x).1] at ht

theorem maximal_envelope (hx : Martingale X F μ) (hi : ∀ i, MemLp (X i) 2 μ)
    {C : ℝ} (hc : ∀ n, ∫ x, X n x ^ 2 ∂μ ≤ C) :
    ∃ W : Ω → ℝ, Measurable W ∧ Integrable W μ ∧ ∀ᵐ x ∂μ, ∀ n, |X n x| ≤ W x := by
  obtain ⟨U,hu,hiu,ha⟩ := upper_envelope hx hi hc
  have hn (n : ℕ) : ∫ x, (-X) n x ^ 2 ∂μ ≤ C := by simpa only [Pi.neg_apply,neg_sq] using hc n
  obtain ⟨V,hv,hiv,hb⟩ := upper_envelope hx.neg (fun n => (hi n).neg) hn
  refine ⟨fun x => max (U x) (V x),hu.sup hv,hiu.sup hiv,?_⟩
  filter_upwards [ha,hb] with x h h' n
  exact abs_le.mpr ⟨neg_le.mp ((h' n).trans (le_max_right _ _)),(h n).trans (le_max_left _ _)⟩

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open scoped Topology
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ m} {X : ℕ → Ω → ℝ}

theorem increment_sq (hx : Martingale X F μ) (hi : ∀ i, MemLp (X i) 2 μ) (n : ℕ) :
    (∫ x, X (n+1) x ^ 2 ∂μ) =
      (∫ x, X n x ^ 2 ∂μ) + ∫ x, (X (n+1) x - X n x) ^ 2 ∂μ := by
  have hp : (∫ x, X n x * X (n+1) x ∂μ) = ∫ x, X n x ^ 2 ∂μ := by
    have h := condExp_mul_of_stronglyMeasurable_left (hx.stronglyAdapted n)
      ((hi n).integrable_mul (hi (n+1))) (hx.integrable (n+1))
    refine (integral_condExp (F.le n) (f:=X n * X (n+1)) (μ:=μ)).symm.trans (integral_congr_ae ?_)
    filter_upwards [h,hx.condExp_ae_eq (Nat.le_succ n)] with x h₁ h₂
    rw [h₁,Pi.mul_apply,h₂,sq]
  have he : (fun x => (X (n+1) x - X n x) ^ 2) =
      fun x => X (n+1) x ^ 2 + X n x ^ 2 - 2*(X n x * X (n+1) x) := by ext;ring
  have hu : Integrable (fun x => 2*(X n x * X (n+1) x)) μ :=
    ((hi n).integrable_mul (hi (n+1))).const_mul 2
  rw [he,integral_sub (show Integrable (fun x => X (n+1) x ^ 2 + X n x ^ 2) μ from (hi (n+1)).integrable_sq.add (hi n).integrable_sq) hu,
    integral_const_mul,integral_add (hi (n+1)).integrable_sq (hi n).integrable_sq,hp]
  ring

theorem mart_bound (hx : Martingale X F μ) (hi : ∀ i, MemLp (X i) 2 μ)
    {v : ℕ → ℝ} (hs : Summable (fun n => v n ^ 2))
    (hb : ∀ n, ∀ᵐ x ∂μ, |X (n+1) x - X n x| ≤ v n) :
    ∃ C : ℝ, ∀ n, ∫ x, X n x ^ 2 ∂μ ≤ C := by
  refine ⟨(∫ x, X 0 x ^ 2 ∂μ) + ∑' i, v i ^ 2,fun n => ?_⟩
  refine le_trans ?_ (add_le_add le_rfl (hs.sum_le_tsum (range n) fun _ _ => sq_nonneg _))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [increment_sq hx hi n,sum_range_succ,← add_assoc]
    apply add_le_add ih
    have ht : Integrable (fun x => (X (n+1) x - X n x)^2) μ :=
      ((hi _).sub (hi _)).integrable_sq
    refine (integral_mono_ae ht (integrable_const (v n ^ 2)) ?_).trans (by simp)
    filter_upwards [hb n] with x h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2


theorem mart_control (hx : Martingale X F μ) (hi : ∀ i, MemLp (X i) 2 μ)
    {v : ℕ → ℝ} (hs : Summable (fun n => v n ^ 2))
    (hb : ∀ n, ∀ᵐ x ∂μ, |X (n+1) x - X n x| ≤ v n) :
    ∃ W L : Ω → ℝ, Measurable W ∧ Integrable W μ ∧ Measurable L ∧
      ∀ᵐ x ∂μ, (∀ n, |X n x| ≤ W x) ∧ Tendsto (fun n => X n x) atTop (𝓝 (L x)) := by
  obtain ⟨C,hC⟩ := mart_bound hx hi hs hb
  obtain ⟨W,hw,hw',ha⟩ := maximal_envelope hx hi hC
  let R : NNReal := ⟨∫ x, ‖W x‖ ∂μ,integral_nonneg fun _ => norm_nonneg _⟩
  have ht (n : ℕ) : eLpNorm (X n) 1 μ ≤ (R:ENNReal) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hx.integrable n),← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (integral_mono_ae (hx.integrable n).norm hw'.norm ?_)
    filter_upwards [ha] with x h
    change ‖X n x‖ ≤ ‖W x‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (h n).trans (le_abs_self _)
  exact ⟨W,_,hw,hw',Filtration.stronglyMeasurable_limit_process'.measurable,
    ha.and (hx.submartingale.ae_tendsto_limitProcess ht)⟩

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open scoped Topology
variable {S : Type*} [Fintype S]

structure Mixing (S : Type*) [Fintype S] where
  P : S → S → ℝ
  o : S
  c : ℝ
  pos : 0 < c
  cap : c ≤ 1
  lo : ∀ i j, c ≤ P i j
  prob : ∀ i, ∑ j, P i j = 1

namespace Mixing

variable (T : Mixing S)

def act (f : S → ℝ) (i : S) := ∑ j, T.P i j * f j
def rate := 1-T.c

theorem rate_nn : 0 ≤ T.rate := sub_nonneg.mpr T.cap
theorem rate_lt : T.rate < 1 := sub_lt_self _ T.pos

theorem act_bound {f : S → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ b) (i : S) :
    |T.act f i| ≤ b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, T.P i j * b := by
      refine sum_le_sum fun j _ => ?_
      have ht := T.pos.le.trans (T.lo i j)
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (h j) ht
    _ = b := by rw [← sum_mul,T.prob,one_mul]

theorem contract {f : S → ℝ} {b : ℝ} (h : ∀ i j, f i - f j ≤ b) (i j : S) :
    T.act f i - T.act f j ≤ T.rate*b := by
  obtain ⟨u,_,hu⟩ := exists_min_image univ f ⟨T.o,mem_univ _⟩
  let R := fun i k => T.P i k - if k = T.o then T.c else 0
  have hr (i k : S) : 0 ≤ R i k := by
    unfold R
    split
    · exact sub_nonneg.mpr (T.lo _ _)
    exact sub_nonneg.mpr (T.pos.le.trans (T.lo _ _))
  have hs (i : S) : ∑ k, R i k = T.rate := by
    simp [R,sum_sub_distrib,T.prob,rate]
  have he (i : S) : ∑ k, R i k * f k = T.act f i - T.c * f T.o := by
    simp [R,sub_mul,sum_sub_distrib,ite_mul,act]
  have h1 (i : S) : T.rate*f u ≤ T.act f i - T.c*f T.o := by
    rw [← he,← hs i,sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hu k (mem_univ _)) (hr i k)
  have h2 : T.act f i - T.c*f T.o ≤ T.rate*(f u+b) := by
    rw [← he,← hs i,sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by linarith [h k u]) (hr i k)
  linarith [h1 j]

def walk (f : S → ℝ) : ℕ → S → ℝ
  | 0 => f
  | k+1 => T.act (walk f k)

theorem walk_bound {f : S → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ b) (k : ℕ) (i j : S) :
    |T.walk f k i - T.walk f k j| ≤ T.rate^k * (2*b) := by
  induction k generalizing i j with
  | zero =>
    simp only [walk,pow_zero,one_mul]
    exact (abs_sub _ _).trans (by linarith [h i,h j])
  | succ k ih =>
    have ht (i j : S) := T.contract (fun u v => (abs_le.mp (ih u v)).2) i j
    rw [walk,pow_succ',mul_assoc]
    exact abs_sub_le_iff.mpr ⟨ht i j,ht j i⟩

end Mixing
end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open scoped Topology
variable {S : Type*} [Fintype S]


namespace Mixing
variable (T : Mixing S) {δ : ℕ → ℝ}

def width (δ : ℕ → ℝ) (n : ℕ) := ∑' k : ℕ, T.rate ^ k * (2*δ (n+k))

theorem width_terms (h : ∀ n, 0 ≤ δ n) {B : ℝ} (hb : ∀ n, δ n ≤ B) (n : ℕ) :
    Summable (fun k : ℕ => T.rate ^ k * (2*δ (n+k))) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg T.rate_nn _) (mul_nonneg (by norm_num) (h _)))
    (fun k => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _) (by norm_num)) (pow_nonneg T.rate_nn k))
    ((summable_geometric_of_lt_one T.rate_nn T.rate_lt).mul_right (2*B))

theorem width_nn (h : ∀ n, 0 ≤ δ n) (n : ℕ) : 0 ≤ T.width δ n :=
  tsum_nonneg fun _ => mul_nonneg (pow_nonneg T.rate_nn _) (mul_nonneg (by norm_num) (h _))

theorem width_max (h : ∀ n, 0 ≤ δ n) {B : ℝ} (hb : ∀ n, δ n ≤ B) (n : ℕ) :
    T.width δ n ≤ ∑' k : ℕ, T.rate ^ k * (2*B) :=
  (T.width_terms h hb n).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _) (by norm_num)) (pow_nonneg T.rate_nn k))
    ((summable_geometric_of_lt_one T.rate_nn T.rate_lt).mul_right (2*B))

theorem width_rec (h : ∀ n, 0 ≤ δ n) {B : ℝ} (hb : ∀ n, δ n ≤ B) (n : ℕ) :
    T.width δ n = 2*δ n + T.rate * T.width δ (n+1) := by
  unfold width
  rw [(T.width_terms h hb n).tsum_eq_zero_add,← tsum_mul_left]
  simp only [pow_zero,one_mul,add_zero]
  congr 1
  exact tsum_congr fun k => by rw [pow_succ',mul_assoc,show n+(k+1)=n+1+k by omega]

theorem width_energy (h : ∀ n, 0 ≤ δ n) {B : ℝ} (hb : ∀ n, δ n ≤ B) (n : ℕ) :
    T.width δ n ^ 2 ≤ (4/T.c)*δ n ^ 2 + T.rate*T.width δ (n+1)^2 := by
  have hh := mul_nonneg T.rate_nn (sq_nonneg (2*δ n-T.c*T.width δ (n+1)))
  rw [T.width_rec h hb n]
  have hc := T.pos
  unfold rate at *
  field_simp
  nlinarith

theorem width_sq (h : ∀ n, 0 ≤ δ n) {B : ℝ} (hb : ∀ n, δ n ≤ B)
    (hs : Summable fun n => δ n ^ 2) :
    Summable (fun n => T.width δ n ^ 2) := by
  let D := ∑' k : ℕ, T.rate ^ k * (2*B)
  let C := (4/T.c) * ∑' i, δ i ^ 2
  refine summable_of_sum_range_le (c:=(C+T.rate*D^2)/T.c) (fun i => sq_nonneg _) fun n => ?_
  have ht := sum_le_sum (s:=range n) (fun i _ => T.width_energy h hb i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hi : ∑ i ∈ range n, T.width δ (i+1)^2 ≤ (∑ i ∈ range n,T.width δ i ^ 2)+D^2 := by
    have he := sum_range_succ' (fun i => T.width δ i ^ 2) n
    rw [sum_range_succ] at he
    have hl : T.width δ n ^ 2 ≤ D^2 := pow_le_pow_left₀ (T.width_nn h n) (T.width_max h hb n) _
    linarith [sq_nonneg (T.width δ 0)]
  have hc := T.pos
  have hu : (4/T.c) * ∑ i ∈ range n, δ i ^ 2 ≤ C :=
    mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => sq_nonneg _) (by positivity)
  rw [le_div_iff₀ hc]
  have hj := ht.trans (add_le_add hu (mul_le_mul_of_nonneg_left hi T.rate_nn))
  unfold rate at hj ⊢
  linarith

end Mixing
end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open scoped Topology
variable {S : Type*} [Fintype S]


namespace Mixing
variable (T : Mixing S) {δ : ℕ → ℝ}

variable (f : ℕ → S → ℝ)

def grad (n : ℕ) (i : S) (k : ℕ) :=
  T.walk (f (n+k)) k i - T.walk (f (n+k)) k T.o

def pot (n : ℕ) (i : S) := ∑' k, T.grad f n i k

def offset (n : ℕ) := f n T.o + T.act (T.pot f (n+1)) T.o

theorem grad_next (n : ℕ) (i : S) (k : ℕ) :
    T.grad f n i (k+1) =
    ∑ j, (T.P i j-T.P T.o j)*T.grad f (n+1) j k := by
  unfold grad
  rw [show n+(k+1)=n+1+k by omega,walk]
  simp only [act,mul_sub,sub_mul,sum_sub_distrib]
  rw [← sum_mul,← sum_mul,T.prob,T.prob]
  ring

variable (h : ∀ n, 0 ≤ δ n) {B : ℝ} (hb : ∀ n, δ n ≤ B)
    (hf : ∀ n i, |f n i| ≤ δ n)

include h hb hf in
theorem grad_sum (n : ℕ) (i : S) : Summable (T.grad f n i) :=
  (T.width_terms h hb n).of_norm_bounded fun k => by
    rw [Real.norm_eq_abs]
    exact T.walk_bound (hf (n+k)) k i T.o

include h hb hf in
theorem pot_bound (n : ℕ) (i : S) : |T.pot f n i| ≤ T.width δ n := by
  unfold pot
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (T.grad_sum f h hb hf n i).norm).trans ?_
  refine (T.grad_sum f h hb hf n i).norm.tsum_le_tsum (fun k => ?_) (T.width_terms h hb n)
  rw [Real.norm_eq_abs]
  exact T.walk_bound (hf (n+k)) k i T.o

include h hb hf in
theorem pot_rec (n : ℕ) (i : S) :
    T.pot f n i + T.offset f n = f n i + T.act (T.pot f (n+1)) i := by
  have ht : ∑' k, T.grad f n i (k+1) =
      ∑ j, (T.P i j - T.P T.o j)*T.pot f (n+1) j := by
    simp_rw [T.grad_next f n i]
    rw [Summable.tsum_finsetSum (fun j _ => (T.grad_sum f h hb hf (n+1) j).mul_left _)]
    exact sum_congr rfl fun j _ => tsum_mul_left
  have hz : T.grad f n i 0 = f n i - f n T.o := rfl
  unfold offset
  rw [show T.pot f n i = _ from (T.grad_sum f h hb hf n i).tsum_eq_zero_add,ht,hz]
  simp only [sub_mul,sum_sub_distrib,act]
  ring

end Mixing
end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology

variable {S : Type*} [MeasurableSpace S]
abbrev Scene (S : Type*) := (ℕ → S) × Scales

def history (S : Type*) [MeasurableSpace S] :
    Filtration ℕ (inferInstance : MeasurableSpace (Scene S)) := by
  let H (n : ℕ) : MeasurableSpace (Scene S) :=
    ⟨depends Prod.snd Prod.fst (Set.Iio (n+1)),
      ⟨MeasurableSet.empty, fun _ _ _ => Iff.rfl⟩,
      fun _ h => ⟨h.1.compl,fun x y he => not_congr (h.2 x y he)⟩,
      fun u h => ⟨MeasurableSet.iUnion (fun i => (h i).1), fun x y he => by
        simp only [Set.mem_iUnion]
        exact exists_congr fun i => (h i).2 x y he⟩⟩
  refine ⟨H,?_,fun _ _ h => h.1⟩
  intro i j hij E he
  exact ⟨he.1,fun x y h => he.2 x y fun k hk =>
    h k (lt_of_lt_of_le (show k < i+1 from hk) (Nat.succ_le_succ hij))⟩

theorem current_m (n : ℕ) : Measurable[history S n] (fun z : Scene S => z.2 n) :=
  fun U hu => ⟨((measurable_pi_apply n).comp measurable_snd) hu,fun _ _ h =>
    iff_of_eq (congrArg (fun u => u ∈ U) (h n (Nat.lt_succ_self n)).1)⟩

theorem state_m (n : ℕ) : Measurable[history S n] (fun z : Scene S => z.1 n) :=
  fun U hu => ⟨((measurable_pi_apply n).comp measurable_fst) hu,fun _ _ h =>
    iff_of_eq (congrArg (fun u => u ∈ U) (h n (Nat.lt_succ_self n)).2)⟩

variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

omit [MeasurableSingletonClass S] [Fintype S] in
theorem raw_section {J : Set ℕ} {E : Set ((ℕ → S) × Scales)}
    (he : depends Prod.snd Prod.fst J E) (y : ℕ → S) : localEvent J (Prod.mk y ⁻¹' E) := by
  refine ⟨measurable_prodMk_left he.1,fun x x' h => he.2 _ _ fun i hi => ?_⟩
  exact ⟨h i hi,rfl⟩

theorem raw_depends {J : Set ℕ} {E : Set ((ℕ → S) × Scales)}
    (he : depends Prod.snd Prod.fst J E) {U : Set ℝ} (hu : MeasurableSet U) :
    depends id id J (slice M E ⁻¹' U) := by
  refine ⟨slice_m M he.1 hu,fun y y' h => ?_⟩
  have hh : Prod.mk y ⁻¹' E = Prod.mk y' ⁻¹' E :=
    Set.ext fun x => he.2 (y,x) (y',x) fun i hi => ⟨rfl,(h i hi).2⟩
  have ht : slice M E y = slice M E y' := by
    unfold slice
    rw [hh]
    exact local_same (fun i => M (y i)) (fun i => M (y' i))
      (raw_section he y') fun i hi => congrArg M (h i hi).2
  exact iff_of_eq (congrArg (fun t => t ∈ U) ht)

variable {P : S → S → ℝ}

theorem raw_transition (hP : ∀ i j, 0 ≤ P i j) (h : transition P θ id id) :
    transition P (θ ⊗ₘ source M) Prod.snd Prod.fst := by
  intro n hn E he i j
  let A := {y : ℕ → S | y (n-1) = i}
  let B := {y : ℕ → S | y n = j}
  have hA : MeasurableSet A := (measurable_pi_apply _) (measurableSet_singleton _)
  have hB : MeasurableSet B := (measurable_pi_apply _) (measurableSet_singleton _)
  change (θ ⊗ₘ source M).real ((E ∩ Prod.fst ⁻¹' A) ∩ Prod.fst ⁻¹' B) =
    (θ ⊗ₘ source M).real (E ∩ Prod.fst ⁻¹' A) * P i j
  rw [Set.inter_assoc,← Set.preimage_inter,slice_on M θ he.1 (hA.inter hB),slice_on M θ he.1 hA]
  refine weigh θ (slice_m M he.1) (hP i j) fun U hU => ?_
  rw [← Set.inter_assoc]
  exact h n hn _ (raw_depends M he hU) i j

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology

variable {S : Type*} [MeasurableSpace S]
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable (T : Mixing S)

theorem state_integral (n : ℕ) (g : S → ℝ) (E : Set (Scene S)) :
    (∫ z in E, g (z.1 n) ∂θ ⊗ₘ source M) =
      ∑ i, (θ ⊗ₘ source M).real (E ∩ {z | z.1 n = i}) * g i := by
  have hm (i : S) : MeasurableSet {z : Scene S | z.1 n = i} :=
    ((measurable_pi_apply n).comp measurable_fst) (measurableSet_singleton _)
  rw [finite_readout ((θ ⊗ₘ source M).restrict E) univ (fun z => z.1 n)
    (ae_of_all _ fun _ => mem_univ _) (fun i _ => hm i) g]
  refine sum_congr rfl fun i _ => ?_
  rw [measureReal_def,Measure.restrict_apply (hm i),Set.inter_comm]
  rfl

theorem state_predict (hp : transition T.P θ id id)
    (n : ℕ) (g : S → ℝ) {E : Set (Scene S)} (he : MeasurableSet[history S n] E) :
    (∫ z in E, g (z.1 (n+1)) ∂θ ⊗ₘ source M) =
      ∫ z in E, T.act g (z.1 n) ∂θ ⊗ₘ source M := by
  have hh : depends Prod.snd Prod.fst (Set.Iio (n+1)) E := he
  have ht := raw_transition M θ (fun i j => T.pos.le.trans (T.lo i j)) hp (n+1) (Nat.succ_pos _) E hh
  have hm (i : S) : MeasurableSet {z : Scene S | z.1 (n+1) = i} :=
    ((measurable_pi_apply (n+1)).comp measurable_fst) (measurableSet_singleton _)
  rw [state_integral,state_integral]
  simp only [Mixing.act,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => (θ ⊗ₘ source M).real
    (E ∩ {z | z.1 n = i}) * (T.P i j * g j))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_states (μ:=θ ⊗ₘ source M) measurable_fst n (hh.1.inter (hm j)),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Set.inter_right_comm,← mul_assoc]
  exact congrArg (· * g j) (ht i j)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology

variable {S : Type*} [MeasurableSpace S]
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {G : ℝ → ℝ} {n : ℕ} {E : Set (Scene S)}

theorem emission_slice (y : ℕ → S) (he : MeasurableSet[history S n] E) (hg : Measurable G) :
    (∫ x in Prod.mk y ⁻¹' E, G (x (n+1)) ∂source M y) =
      ∫ _ in Prod.mk y ⁻¹' E, (∫ u, G u ∂M (y (n+1))) ∂source M y := by
  have hh : depends Prod.snd Prod.fst (Set.Iio (n+1)) E := he
  let Q := source M y
  let D := Prod.mk y ⁻¹' E
  let f := fun x : Scales => G (x (n+1))
  have hf : Measurable f := hg.comp (measurable_pi_apply _)
  have h : ∀ U, MeasurableSet U → Q.real (f ⁻¹' U ∩ D) = Q.real (f ⁻¹' U ∩ Set.univ) * Q.real D := by
    intro U hU
    rw [Set.inter_univ]
    have h1 : localEvent (Set.Ici (n+1)) (f ⁻¹' U) := by
      refine ⟨hf hU,fun x y hxy => ?_⟩
      change G (x (n+1)) ∈ U ↔ G (y (n+1)) ∈ U
      rw [hxy (n+1) Set.self_mem_Ici]
    exact local_product (fun i => M (y i)) (Set.disjoint_left.mpr fun i hi hi' =>
      (not_lt.mpr (show n+1 ≤ i from hi)) hi') h1 (raw_section hh y)
  have ht := weigh Q hf measureReal_nonneg h
  have hq : MeasurePreserving (fun x : Scales => x (n+1)) Q (M (y (n+1))) :=
    measurePreserving_eval_infinitePi (fun i => M (y i)) _
  rw [Measure.restrict_univ] at ht
  have hu : (∫ x, f x ∂Q) = ∫ u, G u ∂M (y (n+1)) := by
    have hi := integral_map (μ:=Q) hq.measurable.aemeasurable hg.aestronglyMeasurable
    rw [hq.map_eq] at hi
    exact hi.symm
  rw [hu,mul_comm] at ht
  rw [setIntegral_const,smul_eq_mul]
  exact ht

theorem emission_predict (he : MeasurableSet[history S n] E) (hg : Measurable G)
    {B : ℝ} (hb : ∀ u, |G u| ≤ B) :
    (∫ z in E, G (z.2 (n+1)) ∂θ ⊗ₘ source M) =
      ∫ z in E, (∫ u, G u ∂M (z.1 (n+1))) ∂θ ⊗ₘ source M := by
  have hh := (history S).le n E he
  have hf : Measurable (fun z : Scene S => G (z.2 (n+1))) :=
    hg.comp ((measurable_pi_apply _).comp measurable_snd)
  have hi := bounded_int (θ ⊗ₘ source M) hf (fun _ => hb _)
  have hk : Measurable (fun z : Scene S => ∫ u, G u ∂M (z.1 (n+1))) :=
    (measurable_of_countable (fun i => ∫ u, G u ∂M i)).comp
      (show Measurable (fun z : Scene S => z.1 (n+1)) by fun_prop)
  have ht := bounded_int (θ ⊗ₘ source M) hk (M:=B) fun z => by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ:=M (z.1 (n+1))) (f:=G) (C:=B) (ae_of_all _ fun u => by rw [Real.norm_eq_abs];exact hb u)
  rw [← integral_indicator hh,← integral_indicator hh,
    Measure.integral_compProd (hi.indicator hh),Measure.integral_compProd (ht.indicator hh)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hu := emission_slice M y he hg
  rw [← integral_indicator (measurable_prodMk_left hh),← integral_indicator (measurable_prodMk_left hh)] at hu
  exact hu

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology

variable {S : Type*} [MeasurableSpace S]
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

structure Errors where
  G : ℕ → ℝ → ℝ
  δ : ℕ → ℝ
  B : ℝ
  hm : ∀ n, Measurable (G n)
  nn : ∀ n, 0 ≤ δ n
  bd : ∀ n, δ n ≤ B
  small : ∀ n x, |G n x| ≤ δ n
  sq : Summable fun n => δ n ^ 2

variable (T : Mixing S) (e : Errors)
def bias (n : ℕ) (i : S) := ∫ u, e.G n u ∂M i
def value := T.pot (bias M e)
def carry (n : ℕ) := T.act (value M T e (n+1))
def chargeMean := T.offset (bias M e)

def innovation (n : ℕ) (z : Scene S) :=
  (e.G (n+1) (z.2 (n+1)) - bias M e (n+1) (z.1 (n+1))) +
    (value M T e (n+1) (z.1 (n+1)) - carry M T e n (z.1 n))

def running (n : ℕ) (z : Scene S) := ∑ k ∈ range n, innovation M T e k z

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] in
theorem bias_bound (n : ℕ) (i : S) : |bias M e n i| ≤ e.δ n := by
  simpa [bias,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ:=M i) (f:=e.G n)
    (C:=e.δ n) (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact e.small n u)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem carry_bound (n : ℕ) (i : S) : |carry M T e n i| ≤ T.width e.δ (n+1) :=
  T.act_bound (T.pot_bound (bias M e) e.nn e.bd (bias_bound M e) (n+1)) i

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem innovate_bound (n : ℕ) (z : Scene S) :
    |innovation M T e n z| ≤ 2*e.δ (n+1) + 2*T.width e.δ (n+1) := by
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact (abs_sub _ _).trans (by linarith [e.small (n+1) (z.2 (n+1)),bias_bound M e (n+1) (z.1 (n+1))])
  refine (abs_sub _ _).trans ?_
  have ht : |value M T e (n+1) (z.1 (n+1))| ≤ T.width e.δ (n+1) :=
    T.pot_bound (bias M e) e.nn e.bd (bias_bound M e) _ _
  linarith [carry_bound M T e n (z.1 n)]

omit [∀ i, IsProbabilityMeasure (M i)] in
theorem innovate_m (n : ℕ) : Measurable[history S (n+1)] (innovation M T e n) := by
  let : MeasurableSpace (Scene S) := history S (n+1)
  exact (((e.hm _).comp (current_m _)).sub ((measurable_of_countable (bias M e _)).comp
    (state_m _))).add (((measurable_of_countable (value M T e _)).comp (state_m _)).sub
      ((measurable_of_countable (carry M T e _)).comp
        ((state_m n).mono ((history S).mono (Nat.le_succ n)) le_rfl)))

omit [∀ i, IsProbabilityMeasure (M i)] in
theorem running_adapted : StronglyAdapted (history S) (running M T e) := by
  intro n
  let : MeasurableSpace (Scene S) := history S n
  refine (Finset.measurable_fun_sum (range n) fun k hk => ?_).stronglyMeasurable
  exact (innovate_m M T e k).mono ((history S).mono (mem_range.mp hk)) le_rfl

theorem running_two (n : ℕ) : MemLp (running M T e n) 2 (θ ⊗ₘ source M) := by
  refine memLp_finsetSum (range n) fun i _ => ?_
  exact MemLp.of_bound ((innovate_m M T e i).mono ((history S).le _) le_rfl).aestronglyMeasurable _
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact innovate_bound M T e i x)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology

variable {S : Type*} [MeasurableSpace S]
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable (T : Mixing S) (e : Errors)

theorem state_int (n : ℕ) (f : S → ℝ) :
    Integrable (fun z : Scene S => f (z.1 n)) (θ ⊗ₘ source M) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => |f i|)).bddAbove
  have hm : Measurable (fun z : Scene S => f (z.1 n)) :=
    (measurable_of_countable f).comp (show Measurable (fun z : Scene S => z.1 n) by fun_prop)
  exact bounded_int _ hm (M:=c) fun z => hc (Set.mem_range_self _)

theorem innovation_zero (hp : transition T.P θ id id)
    (n : ℕ) {E : Set (Scene S)} (he : MeasurableSet[history S n] E) :
    ∫ z in E, innovation M T e n z ∂θ ⊗ₘ source M = 0 := by
  have hm : Measurable (fun z : Scene S => e.G (n+1) (z.2 (n+1))) :=
    (e.hm _).comp ((measurable_pi_apply _).comp measurable_snd)
  have hi := (bounded_int (θ ⊗ₘ source M) hm (fun _ => e.small (n+1) _)).integrableOn (s:=E)
  have ha := (state_int M θ (n+1) (bias M e (n+1))).integrableOn (s:=E)
  have hb := (state_int M θ (n+1) (value M T e (n+1))).integrableOn (s:=E)
  have hc := (state_int M θ n (carry M T e n)).integrableOn (s:=E)
  unfold innovation
  rw [integral_add (show IntegrableOn (fun z : Scene S => e.G (n+1) (z.2 (n+1)) - bias M e (n+1) (z.1 (n+1))) E (θ ⊗ₘ source M) from hi.sub ha) (show IntegrableOn (fun z : Scene S => value M T e (n+1) (z.1 (n+1)) - carry M T e n (z.1 n)) E (θ ⊗ₘ source M) from hb.sub hc),integral_sub hi ha,integral_sub hb hc]
  have h1 := emission_predict M θ he (e.hm (n+1)) (e.small (n+1))
  have h2 := state_predict M θ T hp n (value M T e (n+1)) he
  unfold carry bias
  rw [h1,h2,sub_self,sub_self,add_zero]

theorem martingale_running (hp : transition T.P θ id id) :
    Martingale (running M T e) (history S) (θ ⊗ₘ source M) := by
  have ht (n : ℕ) := (running_two M θ T e n).integrable one_le_two
  refine martingale_of_setIntegral_eq_succ (running_adapted M T e) ht fun n E he => ?_
  have h1 : Integrable (innovation M T e n) (θ ⊗ₘ source M) :=
    bounded_int _ ((innovate_m M T e n).mono ((history S).le _) le_rfl) (innovate_bound M T e n)
  have h2 : running M T e (n+1) = fun z => running M T e n z + innovation M T e n z := by
    ext z
    exact sum_range_succ _ _
  rw [h2,integral_add (ht n).integrableOn h1.integrableOn,innovation_zero M θ T e hp n he,add_zero]

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology

variable {S : Type*} [MeasurableSpace S]
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable (T : Mixing S) (e : Errors)

def residualSum (n : ℕ) (x : Scales) :=
  ∑ i ∈ Icc 1 n, (e.G i (x i) - chargeMean M T e i)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem running_eq (n : ℕ) (z : Scene S) :
    residualSum M T e n z.2 = running M T e n z + carry M T e 0 (z.1 0) - carry M T e n (z.1 n) := by
  induction n with
  | zero => simp [residualSum,running]
  | succ n ih =>
    have hr : value M T e (n+1) (z.1 (n+1)) + chargeMean M T e (n+1) =
      bias M e (n+1) (z.1 (n+1)) + carry M T e (n+1) (z.1 (n+1)) :=
        T.pot_rec _ e.nn e.bd (bias_bound M e) _ _
    unfold residualSum running at *
    rw [sum_Icc_succ_top (by omega),sum_range_succ,ih]
    unfold innovation
    linarith

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem carry_zero (y : ℕ → S) : Tendsto (fun n => carry M T e n (y n)) atTop (𝓝 0) := by
  have ht := (T.width_sq e.nn e.bd e.sq).tendsto_atTop_zero
  have hu : Tendsto (fun n => T.width e.δ n) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,Real.sqrt_sq (T.width_nn e.nn _)] using ht.sqrt
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs];exact carry_bound M T e n (y n))
    (hu.comp (tendsto_add_atTop_nat 1))

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem width_sum : Summable (fun k => (2*e.δ (k+1)+2*T.width e.δ (k+1))^2) := by
  have h := (summable_nat_add_iff 1).mpr (e.sq.add (T.width_sq e.nn e.bd e.sq))
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (h.mul_left 8)
  intro k
  nlinarith [sq_nonneg (e.δ (k+1)-T.width e.δ (k+1))]

theorem residual_control (hp : transition T.P θ id id) :
    ∃ W : Scene S → ℝ, Integrable W (θ ⊗ₘ source M) ∧
      ∀ᵐ z ∂θ ⊗ₘ source M, (∀ n, |residualSum M T e n z.2| ≤ W z) ∧
        ∃ a : ℝ, Tendsto (fun n => residualSum M T e n z.2) atTop (𝓝 a) := by
  obtain ⟨V,L,_,hi,_,hh⟩ := mart_control (martingale_running M θ T e hp)
    (running_two M θ T e) (width_sum T e) (fun n => ae_of_all _ fun z => by
      unfold running
      rw [sum_range_succ,add_sub_cancel_left]
      exact innovate_bound M T e n z)
  let D := ∑' k : ℕ, T.rate ^ k * (2*e.B)
  have hc (n : ℕ) (z : Scene S) : |carry M T e n (z.1 n)| ≤ D :=
    (carry_bound M T e n _).trans (T.width_max e.nn e.bd _)
  refine ⟨fun z => V z + D + D,(hi.add (integrable_const _)).add (integrable_const _),?_⟩
  filter_upwards [hh] with z hz
  constructor
  · intro n
    rw [running_eq]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hz.1 n) (hc 0 z))) (hc n z))
  refine ⟨L z + carry M T e 0 (z.1 0),?_⟩
  simp_rw [running_eq]
  simpa only [sub_zero] using (hz.2.add_const (carry M T e 0 (z.1 0))).sub (carry_zero M T e z.1)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]


theorem clipped_errors (l : BandLaw m) {δ : ℕ → ℝ} (hn : narrow p l δ)
    (hs : Summable fun n => δ n ^ 2) :
    ∃ e : Errors, ∀ n, ∀ᵐ x ∂m, e.G n x = noise (p n) x := by
  have hh (n : ℕ) : 0 ≤ δ n := by
    have ha : l.a ∈ Set.Icc l.a l.d := ⟨le_rfl,l.had⟩
    simpa using hn n l.a ha l.a ha rfl
  let G := fun n x => if |noise (p n) x| ≤ δ n then noise (p n) x else 0
  have hm (n : ℕ) : Measurable (G n) := by
    have h : MeasurableSet {x | |noise (p n) x| ≤ δ n} :=
      measurableSet_le (continuous_abs.measurable.comp (noise_m _)) measurable_const
    exact Measurable.ite h (noise_m _) measurable_const
  have hg (n : ℕ) (x : ℝ) : |G n x| ≤ δ n := by
    unfold G
    split
    · assumption
    simpa using hh n
  have hb (n : ℕ) : δ n ≤ 1 + ∑' k, δ k ^ 2 := by
    have ht := hs.le_tsum n (fun _ _ => sq_nonneg _)
    nlinarith [sq_nonneg (δ n - 1)]
  refine ⟨⟨G,δ,_,hm,hh,hb,hg,hs⟩,fun n => ?_⟩
  exact (noise_bound (p n) l (hn n)).mono fun _ h => ite_eq_left h

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

theorem errors_on_path (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ] (ha : ∀ i, M i ≪ m)
    (e : Errors) (he : ∀ n, ∀ᵐ u ∂m, e.G n u = noise (p n) u) :
    ∀ᵐ z ∂θ ⊗ₘ source M, ∀ n, e.G n (z.2 n) = noise (p n) (z.2 n) := by
  apply Measure.ae_compProd_of_ae_ae
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun n => ?_
    exact measurableSet_eq_fun ((e.hm n).comp ((measurable_pi_apply n).comp measurable_snd))
      ((noise_m _).comp ((measurable_pi_apply n).comp measurable_snd))
  refine ae_of_all _ fun y => ae_all_iff.mpr fun n => ?_
  exact (measurePreserving_eval_infinitePi (fun i => M (y i)) n).quasiMeasurePreserving.ae
    ((ha (y n)).ae_le (he n))

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] [Fintype S]

variable (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable (T : Mixing S)

theorem scale_limit (hp : transition T.P θ id id)
    (ha : ∀ i, M i ≪ m) (l : BandLaw m) {δ : ℕ → ℝ} (hn : narrow p l δ)
    (hs : Summable fun n => δ n ^ 2) :
    ∀ᵐ w ∂reportsLaw p M θ, ∃ L : Scales → ℝ, Measurable L ∧
      ∀ᵐ x ∂averaged p M (latent p M θ) w,
        centered (centerAt (averaged p M (latent p M θ) w)) L x := by
  obtain ⟨e,he⟩ := clipped_errors p l hn hs
  obtain ⟨W,hw,h⟩ := residual_control M θ T e hp
  let d := fun w n => cumMean p w n + ∑ i ∈ Icc 1 n, chargeMean M T e i
  let Y := fun n x => total x n - d (packet p x) n
  have hm (n : ℕ) : Measurable (Y n) := by
    have h1 : Measurable (fun x => total x n) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_log.comp (measurable_pi_apply i)
    have h2 : Measurable (fun x => cumMean p (packet p x) n) :=
      Finset.measurable_fun_sum _ fun i _ =>
        (bin_m (p i) (binConditional m (p i).g log)).comp (measurable_pi_apply i)
    exact h1.sub (h2.add measurable_const)
  have hh : ∀ᵐ z ∂θ ⊗ₘ source M, (∀ n, |Y n z.2| ≤ W z) ∧
      ∃ a : ℝ, Tendsto (fun n => Y n z.2) atTop (𝓝 a) := by
    filter_upwards [h,errors_on_path p M θ ha e he] with z hz hz'
    have hq (n : ℕ) : Y n z.2 = residualSum M T e n z.2 := by
      unfold Y d cumMean total residualSum
      rw [← sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hz' i]
      unfold noise logMean packet
      ring
    simp_rw [hq]
    exact hz
  let Q := (θ ⊗ₘ source M).map Prod.snd
  have hf : MeasurePreserving Prod.snd (θ ⊗ₘ source M) Q := ⟨measurable_snd,rfl⟩
  obtain ⟨V,L,hv,hl,hq⟩ := projected_control hf hm hw hh
  exact reported_center (packet_m p) (averaged_joint p M θ _ (latent_joint p M θ)) (d:=d) hl hv
    (hq.mono fun _ h' => h'.1) (hq.mono fun _ h' => h'.2)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] [Fintype S]

variable (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {A I : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]

variable [Nonempty A] (T : Mixing S)

def wholeMean (Q : Measure (Physical A)) (n : ℕ) :=
  ∑ i ∈ Icc 1 n, ∫ z, log (z.1.1 i) ∂Q

omit [StandardBorelSpace A] [Nonempty A] [Fintype A] in
theorem mean_transfer {Q : Measure (Physical A)} [IsProbabilityMeasure Q]
    {R : Measure Scales} {H : ℝ}
    (hf : MeasurePreserving (fun z : Physical A => z.1.1) Q R)
    (hg : ∀ᵐ x ∂R, goodPath H x) : wholeMean Q = centerAt R := by
  ext n
  have hi (i : ℕ) (hi : i ∈ Icc 1 n) : Integrable (fun z : Physical A => log (z.1.1 i)) Q := by
    refine (integrable_const H).mono' (measurable_log.comp ((measurable_pi_apply i).comp hf.measurable)).aestronglyMeasurable ?_
    filter_upwards [hf.quasiMeasurePreserving.ae hg] with z hz
    rw [Real.norm_eq_abs]
    exact (hz i (mem_Icc.mp hi).1).2
  have hm : Measurable (fun x => total x n) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_log.comp (measurable_pi_apply i)
  have he := integral_map (μ:=Q) hf.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hf.map_eq] at he
  unfold wholeMean centerAt
  rw [← integral_finsetSum _ hi]
  exact he.symm

theorem whole_center (hp : transition T.P θ id id)
    (ha : ∀ i, M i ≪ m) (l : BandLaw m) {δ : ℕ → ℝ} (hn : narrow p l δ)
    (hs : Summable fun n => δ n ^ 2) :
    ∀ᵐ w ∂reportsLaw p M θ, ∃ L : Scales → ℝ, Measurable L ∧
      ∀ᵐ z ∂givenReports p M θ b O hq μ w,
        centered (wholeMean (givenReports p M θ b O hq μ w)) L z.1.1 := by
  have hf := physical_law p M θ _ (latent_joint p M θ) μ (cOut b O hq) (given_joint p M θ b O hq μ)
  filter_upwards [scale_limit p M θ T hp ha l hn hs,admissible p M θ ha,hf] with w hw hac h
  obtain ⟨L,hL,hl⟩ := hw
  rw [averaged_eq] at hl
  let R := stream (byReport p M w) ∘ₘ latent p M θ w
  have h1 : MeasurePreserving Prod.fst (givenReports p M θ b O hq μ w) (R.prod μ) := by
    rw [h]
    exact ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have h2 : MeasurePreserving (fun z : Physical A => z.1.1) (givenReports p M θ b O hq μ w) R :=
    measurePreserving_fst.comp h1
  rw [mean_transfer h2 (support_paths l _ _ hac)]
  exact ⟨L,hL,h2.quasiMeasurePreserving.ae hl⟩

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] [Fintype S]

variable (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {A I : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]

variable [Nonempty A] (T : Mixing S)

def upperLimit (Q : Measure (Physical A)) :=
  ∃ Z : Physical A → ℝ, Measurable Z ∧ (∀ᵐ z ∂Q, corrected z (wholeMean Q) (Z z)) ∧
    Q.map Z ≪ volume ∧ Q.map (fun z => exp (Z z)) ≪ volume ∧
    ∀ U : Set (Letters A), InCompletedTail (Q.map Prod.snd) U →
      ∃ E : Set ℝ, MeasurableSet E ∧ (Z ⁻¹' E) =ᵐ[Q] Prod.snd ⁻¹' U

theorem markov_square (hp : transition T.P θ id id)
    (ha : ∀ i, M i ≪ m) (l : BandLaw m) {δ : ℕ → ℝ} (hn : narrow p l δ)
    (hs : Summable fun n => δ n ^ 2) :
    ∀ᵐ w ∂reportsLaw p M θ, upperLimit (givenReports p M θ b O hq μ w) := by
  have hb (i j : S) : T.c ≤ T.P i j ∧ T.P i j ≤ 1 := by
    refine ⟨T.lo _ _,?_⟩
    exact (single_le_sum (f:=T.P i) (fun k _ => T.pos.le.trans (T.lo _ _)) (mem_univ j)).trans_eq (T.prob i)
  have hu := markov_centered_limit p M θ b O hq μ l ha T.pos hb hp
  filter_upwards [whole_center p M θ b O hq μ T hp ha l hn hs,hu] with w hw hh
  obtain ⟨L,hL,hc⟩ := hw
  obtain ⟨hd,ht⟩ := hh _ L hL hc
  let Z := fun z : Physical A => z.1.2 + L z.1.1
  have hm : Measurable Z := (measurable_snd.comp measurable_fst).add
    (hL.comp (measurable_fst.comp measurable_fst))
  refine ⟨Z,hm,?_,hd,exp_density hm hd,ht⟩
  filter_upwards [hc] with z hz
  unfold centered at hz
  unfold corrected Z
  simpa only [← add_sub_assoc] using hz.const_add z.1.2

theorem markov_summable_resets (hp : transition T.P θ id id)
    (ha : ∀ i, M i ≪ m) (l : BandLaw m) (r : Resets)
    {Γ C : ℝ} (hΓ : 0 < Γ) (hn : narrow p l (fun n => C * envelope r Γ n))
    (hs : Summable fun k => exp (-2*r.g (r.s k))) :
    ∀ᵐ w ∂reportsLaw p M θ, upperLimit (givenReports p M θ b O hq μ w) :=
  markov_square p M θ b O hq μ T hp ha l hn (envelope_series r hΓ hs C)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology

variable {D A : Type*} [MeasurableSpace D] [MeasurableSpace A]

def selector (K : Kernel D (Physical A)) (v : D × Physical A) :=
  limsup (fun n => v.2.1.2 + total v.2.1.1 n - wholeMean (K v.1) n) atTop

theorem selector_m (K : Kernel D (Physical A)) : Measurable (selector K) := by
  have hm (n : ℕ) : Measurable (fun w => wholeMean (K w) n) := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    have hl : Measurable (fun z : Physical A => log (z.1.1 i)) :=
      measurable_log.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
    exact (StronglyMeasurable.integral_kernel (κ:=K) hl.stronglyMeasurable).measurable
  refine Measurable.limsup fun n => ?_
  have ht : Measurable (fun v : D × Physical A => total v.2.1.1 n) :=
    Finset.measurable_fun_sum _ fun i _ =>
      measurable_log.comp ((measurable_pi_apply i).comp (measurable_fst.comp
        (measurable_fst.comp measurable_snd)))
  exact ((measurable_snd.comp (measurable_fst.comp measurable_snd)).add ht).sub
    ((hm n).comp measurable_fst)

theorem select_limit {K : Kernel D (Physical A)} {w : D} (h : upperLimit (K w)) :
    let Z := fun z => selector K (w,z)
    (∀ᵐ z ∂K w, corrected z (wholeMean (K w)) (Z z)) ∧
      (K w).map Z ≪ volume ∧ (K w).map (fun z => exp (Z z)) ≪ volume ∧
      ∀ U : Set (Letters A), InCompletedTail ((K w).map Prod.snd) U →
        ∃ E : Set ℝ, MeasurableSet E ∧ (Z ⁻¹' E) =ᵐ[K w] Prod.snd ⁻¹' U := by
  intro Z
  obtain ⟨Y,_,hy,ha,hb,ht⟩ := h
  have he : Z =ᵐ[K w] Y := hy.mono fun _ hz => (show Tendsto _ _ _ from hz).limsup_eq
  have he' : (fun z => exp (Z z)) =ᵐ[K w] (fun z => exp (Y z)) :=
    he.mono fun _ hz => congrArg exp hz
  rw [Measure.map_congr he, Measure.map_congr he']
  refine ⟨?_,ha,hb,?_⟩
  · filter_upwards [hy,he] with z hz hz'
    rwa [hz']
  intro U hU
  obtain ⟨E,hE,h'⟩ := ht U hU
  refine ⟨E,hE,EventuallyEq.trans ?_ h'⟩
  filter_upwards [he] with z hz
  exact congrArg (fun x => x ∈ E) hz

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology

theorem limit_event {Ω : Type*} [MeasurableSpace Ω]
    {g : ℕ → Ω → ℝ} {f : Ω → ℝ} (hg : ∀ i, Measurable (g i)) (hf : Measurable f) :
    MeasurableSet {x | Tendsto (fun i => g i x) atTop (𝓝 (f x))} := by
  have he : {x | Tendsto (fun i => g i x) atTop (𝓝 (f x))} =
      ⋂ q : ℚ, ⋂ (_ : 0 < (q:ℝ)), ⋃ N : ℕ, ⋂ n ≥ N, {x | dist (g n x) (f x) < q} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion,Metric.tendsto_nhds,eventually_atTop]
    constructor
    · exact fun h q hq => h q hq
    intro h ε hε
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hε
    obtain ⟨N,hN⟩ := h q hq
    exact ⟨N,fun i hi => (hN i hi).trans hq'⟩
  rw [he]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_lt ((hg n).dist hf) measurable_const

theorem joint_limit {D A : Type*} [MeasurableSpace D] [MeasurableSpace A]
    {ν : Measure D} [IsProbabilityMeasure ν] {K : Kernel D (Physical A)} [IsMarkovKernel K]
    {P : Measure (Physical A)} {R : Physical A → D} (hr : Measurable R)
    (hj : ν ⊗ₘ K = P.map (fun z => (R z,z))) (hu : ∀ᵐ w ∂ν, upperLimit (K w)) :
    ∀ᵐ z ∂P, corrected z (wholeMean (K (R z))) (selector K (R z,z)) := by
  have hm (n : ℕ) : Measurable (fun w => wholeMean (K w) n) := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    have hl : Measurable (fun z : Physical A => log (z.1.1 i)) :=
      measurable_log.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
    exact (StronglyMeasurable.integral_kernel (κ:=K) hl.stronglyMeasurable).measurable
  have h : ∀ᵐ v ∂ν ⊗ₘ K, corrected v.2 (wholeMean (K v.1)) (selector K v) := by
    apply Measure.ae_compProd_of_ae_ae
    · refine limit_event ?_ (selector_m K)
      intro n
      have ht : Measurable (fun v : D × Physical A => total v.2.1.1 n) :=
        Finset.measurable_fun_sum _ fun i _ =>
          measurable_log.comp ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
      exact ((measurable_snd.comp (measurable_fst.comp measurable_snd)).add ht).sub
        ((hm n).comp measurable_fst)
    exact hu.mono fun _ hw => (select_limit hw).1
  rw [hj] at h
  exact ae_of_ae_map (hr.prodMk measurable_id).aemeasurable h

end Irregular.Posterior
end
end
#print axioms Irregular.Posterior.dominated_center
#print axioms Irregular.Posterior.reported_center
#print axioms Irregular.Posterior.projected_control
#print axioms Irregular.Posterior.roof_ge
#print axioms Irregular.Posterior.roof_adapted
#print axioms Irregular.Posterior.roof_two
#print axioms Irregular.Posterior.roof_pull
#print axioms Irregular.Posterior.roof_step
#print axioms Irregular.Posterior.square_diff
#print axioms Irregular.Posterior.roof_energy
#print axioms Irregular.Posterior.roof_bound
#print axioms Irregular.Posterior.upper_envelope
#print axioms Irregular.Posterior.maximal_envelope
#print axioms Irregular.Posterior.increment_sq
#print axioms Irregular.Posterior.mart_bound
#print axioms Irregular.Posterior.mart_control
#print axioms Irregular.Posterior.Mixing.rate_nn
#print axioms Irregular.Posterior.Mixing.rate_lt
#print axioms Irregular.Posterior.Mixing.act_bound
#print axioms Irregular.Posterior.Mixing.contract
#print axioms Irregular.Posterior.Mixing.walk_bound
#print axioms Irregular.Posterior.Mixing.width_terms
#print axioms Irregular.Posterior.Mixing.width_nn
#print axioms Irregular.Posterior.Mixing.width_max
#print axioms Irregular.Posterior.Mixing.width_rec
#print axioms Irregular.Posterior.Mixing.width_energy
#print axioms Irregular.Posterior.Mixing.width_sq
#print axioms Irregular.Posterior.Mixing.grad_next
#print axioms Irregular.Posterior.Mixing.grad_sum
#print axioms Irregular.Posterior.Mixing.pot_bound
#print axioms Irregular.Posterior.Mixing.pot_rec
#print axioms Irregular.Posterior.current_m
#print axioms Irregular.Posterior.state_m
#print axioms Irregular.Posterior.raw_section
#print axioms Irregular.Posterior.raw_depends
#print axioms Irregular.Posterior.raw_transition
#print axioms Irregular.Posterior.state_integral
#print axioms Irregular.Posterior.state_predict
#print axioms Irregular.Posterior.emission_slice
#print axioms Irregular.Posterior.emission_predict
#print axioms Irregular.Posterior.bias_bound
#print axioms Irregular.Posterior.carry_bound
#print axioms Irregular.Posterior.innovate_bound
#print axioms Irregular.Posterior.innovate_m
#print axioms Irregular.Posterior.running_adapted
#print axioms Irregular.Posterior.running_two
#print axioms Irregular.Posterior.state_int
#print axioms Irregular.Posterior.innovation_zero
#print axioms Irregular.Posterior.martingale_running
#print axioms Irregular.Posterior.running_eq
#print axioms Irregular.Posterior.carry_zero
#print axioms Irregular.Posterior.width_sum
#print axioms Irregular.Posterior.residual_control
#print axioms Irregular.Posterior.clipped_errors
#print axioms Irregular.Posterior.errors_on_path
#print axioms Irregular.Posterior.scale_limit
#print axioms Irregular.Posterior.mean_transfer
#print axioms Irregular.Posterior.whole_center
#print axioms Irregular.Posterior.markov_square
#print axioms Irregular.Posterior.markov_summable_resets
#print axioms Irregular.Posterior.selector_m
#print axioms Irregular.Posterior.select_limit
#print axioms Irregular.Posterior.limit_event
#print axioms Irregular.Posterior.joint_limit
