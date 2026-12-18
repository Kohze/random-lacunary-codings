import FilterData
import HistoryTransfer

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A] {s n : ℕ} {R C : ℝ}
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterBlock
variable (d : FilterBlock p q κ s n R C) (F : Incoming A s R) (B : ℝ)

def budgetWeighted (t : ℕ) (z : (Scales × ℝ) × Letters A) :=
  exp (-(d.V z.1.1 t)/2) *
    cutDensity (F.f z.1.1 z.2) (d.L z.1.1) s t (budgetCap (d.V z.1.1) B) (z.1.2,z.2)

theorem budgetWeighted_measurable (t : ℕ) : Measurable (d.budgetWeighted F B t) := by
  have hb (j : ℕ) : Measurable fun x => budgetCap (d.V x) B j :=
    ((d.hv j).sub measurable_const).sub measurable_const
  have h₀ := (class_cut_measurable (f:=fun (_ : Scales) (_ : ℝ) => (1:ℝ))
    measurable_const d.hl hb s t).comp
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
  have he : d.budgetWeighted F B t = fun z : (Scales × ℝ) × Letters A =>
      exp (-(d.V z.1.1 t)/2) * (F.value z *
        cutDensity (fun _ => 1) (d.L z.1.1) s t (budgetCap (d.V z.1.1) B) (z.1.2,z.2)) := by
    funext z
    by_cases h : (z.1.2,z.2) ∈ survived (d.L z.1.1) s t (budgetCap (d.V z.1.1) B) <;>
      simp [budgetWeighted,Incoming.value,cutDensity,h]
  rw [he]
  exact (Real.measurable_exp.comp
    (((d.hv t).comp (measurable_fst.comp measurable_fst)).neg.div_const 2)).mul (F.joint.mul h₀)

private theorem budget_splice_le {t : ℕ} (ht : t ∈ Icc s n)
    (w : Letters A) (v : Scales × ℝ) (y : Letters A) :
    d.budgetWeighted F B t (v,spliceWord s (w,y)) ^ 2 ≤
      exp (-B-(t:ℝ)^(1/3:ℝ)) * F.value (v,w)^2 *
        testLikelihood (Icc s t) (d.L v.1 v.2) y := by
  let a := spliceWord s (w,y)
  have hF : F.f v.1 a = F.f v.1 w :=
    F.prior _ _ _ (fun i hi => by simp [a,spliceWord,hi])
  have he : through (d.L v.1) s t (v.2,a) = testLikelihood (Icc s t) (d.L v.1 v.2) y := by
    unfold through testLikelihood
    apply prod_congr rfl
    intro i hi
    simp [a,spliceWord,not_lt.mpr (mem_Icc.mp hi).1]
  have hp : 0 ≤ testLikelihood (Icc s t) (d.L v.1 v.2) y :=
    prod_nonneg fun i hi => (d.hn _ _ i (Icc_subset_Icc le_rfl (mem_Icc.mp ht).2 hi) _).1
  change (exp (-(d.V v.1 t)/2) *
    cutDensity (F.f v.1 a) (d.L v.1) s t (budgetCap (d.V v.1) B) (v.2,a))^2 ≤ _
  rw [hF,cutDensity]
  by_cases h : (v.2,a) ∈ survived (d.L v.1) s t (budgetCap (d.V v.1) B)
  · have hu := h t (mem_Icc.mpr ⟨(mem_Icc.mp ht).1,le_rfl⟩)
    rw [he] at hu
    rw [Set.indicator_of_mem h,he,mul_pow,mul_pow,← mul_assoc]
    have hx : exp (-(d.V v.1 t)/2)^2 * exp (budgetCap (d.V v.1) B t) =
        exp (-B-(t:ℝ)^(1/3:ℝ)) := by
      rw [sq,← exp_add,← exp_add]
      unfold budgetCap
      congr 1
      ring
    refine (mul_le_mul_of_nonneg_left
      (show (testLikelihood (Icc s t) (d.L v.1 v.2) y)^2 ≤ _ from
        (sq _).trans_le (mul_le_mul_of_nonneg_right hu hp)) (by positivity)).trans_eq ?_
    rw [← hx]
    unfold Incoming.value
    ring
  rw [Set.indicator_of_notMem h,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) hp

variable [Countable A] [MeasurableSingletonClass A]

/-- At a fixed prefix only the budget cutoff is used. The history may
    influence the incoming density through letters strictly before s. -/
theorem budget_energy {t : ℕ} (ht : t ∈ Icc s n) (hI : F.finite p q) :
    Integrable (fun z => d.budgetWeighted F B t z ^ 2) (jointLaw p q) ∧
    (∫ z, d.budgetWeighted F B t z ^ 2 ∂jointLaw p q) ≤
      exp (-B-(t:ℝ)^(1/3:ℝ)) * F.energy p q := by
  let μ := (Measure.infinitePi p).prod (volume : Measure ℝ)
  let Q := Measure.infinitePi q
  let c := exp (-B-(t:ℝ)^(1/3:ℝ))
  refine history_transfer μ q s _ F.value (d.budgetWeighted_measurable F B t) hI ?_
  unfold Incoming.finite jointLaw at hI
  filter_upwards [hI.prod_left_ae] with w hw
  let Z := fun z : (Scales × ℝ) × Letters A =>
    d.budgetWeighted F B t (z.1,spliceWord s (w,z.2))^2
  have hm : Measurable Z :=
    ((d.budgetWeighted_measurable F B t).comp (measurable_fst.prodMk
      ((splice_preserves q s).measurable.comp (measurable_const.prodMk measurable_snd)))).pow_const 2
  have hp (v : Scales × ℝ) : Integrable (fun y => Z (v,y)) Q ∧
      (∫ y, Z (v,y) ∂Q) ≤ c * F.value (v,w)^2 := by
    have hi : Icc s t ⊆ Icc s n := Icc_subset_Icc le_rfl (mem_Icc.mp ht).2
    obtain ⟨_,hi',he⟩ := test_likelihood q (Icc s t) (d.L v.1 v.2)
      (fun i h y => (d.hn _ _ i (hi h) y).1)
      (fun i h => d.hi _ _ i (hi h)) (fun i h => d.hm _ _ i (hi h))
    have hj := hi'.const_mul (c * F.value (v,w)^2)
    have hz : Integrable (fun y => Z (v,y)) Q := by
      refine hj.mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ Z (v,y) from sq_nonneg _)]
      exact d.budget_splice_le F B ht w v y
    refine ⟨hz,(integral_mono hz hj (d.budget_splice_le F B ht w v)).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_of_le_one_right (by unfold c; positivity) he
  have hj : Integrable (fun v => ∫ y, Z (v,y) ∂Q) μ := by
    refine (hw.const_mul c).mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun y =>
      show 0 ≤ Z (v,y) from sq_nonneg _)]
    exact (hp v).2
  have hz : Integrable Z (μ.prod Q) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun v => (hp v).1,?_⟩
    have he (z) : ‖Z z‖ = Z z := abs_of_nonneg (sq_nonneg _)
    simp only [he]
    exact hj
  refine ⟨hz,?_⟩
  change (∫ z, Z z ∂μ.prod Q) ≤ c * ∫ v, F.value (v,w)^2 ∂μ
  rw [integral_prod _ hz,← integral_const_mul]
  exact integral_mono hj (hw.const_mul c) (fun v => (hp v).2)

end FilterBlock
end Irregular
