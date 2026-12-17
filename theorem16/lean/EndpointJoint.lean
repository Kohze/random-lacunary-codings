import Epochs

/-! Positive association for lower events and an independent information test. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Lacunary

private lemma averaged_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f g h : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (af : Antitone f) (ag : Antitone g) (hs : ∀ x, f x * g x ≤ h x) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, h x ∂μ := by
  have hp (x y : ℝ) : f x * g y + f y * g x ≤ h x + h y := by
    rcases le_total x y with hxy | hxy
    · nlinarith [hs x, hs y, mul_nonneg (sub_nonneg.mpr (af hxy)) (sub_nonneg.mpr (ag hxy))]
    · nlinarith [hs x, hs y, mul_nonneg (sub_nonneg.mpr (af hxy)) (sub_nonneg.mpr (ag hxy))]
  have ha (x : ℝ) : f x * (∫ y, g y ∂μ) + (∫ y, f y ∂μ) * g x ≤ h x + ∫ y, h y ∂μ := by
    have t := integral_mono ((hg.const_mul (f x)).add (hf.mul_const (g x)))
      ((integrable_const (h x)).add hh) (hp x)
    simp only [Pi.add_apply] at t
    rw [integral_add (hg.const_mul _) (hf.mul_const _), integral_add (integrable_const _) hh,
      integral_const_mul, integral_mul_const] at t
    simpa using t
  have t := integral_mono ((hf.mul_const _).add (hg.const_mul _))
    (hh.add (integrable_const _)) ha
  simp only [Pi.add_apply] at t
  rw [integral_add (hf.mul_const _) (hg.const_mul _), integral_add hh (integrable_const _),
    integral_mul_const, integral_const_mul] at t
  simp at t
  linarith

private def AssociatedLower {α : Type*} [MeasurableSpace α] [Preorder α] (μ : Measure α) :=
  ∀ A B : Set α, MeasurableSet A → MeasurableSet B → IsLowerSet A → IsLowerSet B →
    μ.real A * μ.real B ≤ μ.real (A ∩ B)

private lemma associated_prod {α : Type*} [MeasurableSpace α] [Preorder α]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (ν : Measure α) [IsProbabilityMeasure ν]
    (ih : AssociatedLower ν) : AssociatedLower (μ.prod ν) := by
  intro A B hA hB a b
  have eval (C : Set (ℝ × α)) (hc : MeasurableSet C) :
      (μ.prod ν).real C = ∫ x, ν.real (Prod.mk x ⁻¹' C) ∂μ := by
    simp only [Measure.real, Measure.prod_apply hc]
    exact (integral_toReal (measurable_measure_prodMk_left hc).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)).symm
  have anti (C : Set (ℝ × α)) (hc : IsLowerSet C) :
      Antitone (fun x => ν.real (Prod.mk x ⁻¹' C)) :=
    fun _ _ h => measureReal_mono fun _ hy => hc (Prod.mk_le_mk.mpr ⟨h, le_rfl⟩) hy
  rw [eval A hA, eval B hB, eval _ (hA.inter hB)]
  refine averaged_lower μ (Measure.integrable_measure_prodMk_left hA (measure_ne_top _ _))
    (Measure.integrable_measure_prodMk_left hB (measure_ne_top _ _))
    (Measure.integrable_measure_prodMk_left (hA.inter hB) (measure_ne_top _ _))
    (anti A a) (anti B b) ?_
  intro x
  exact ih (Prod.mk x ⁻¹' A) (Prod.mk x ⁻¹' B)
    (hA.preimage measurable_prodMk_left) (hB.preimage measurable_prodMk_left)
    (fun _ _ h hy => a (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩) hy)
    (fun _ _ h hy => b (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩) hy)

private lemma associated_pi {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : AssociatedLower (Measure.pi μ) := by
  induction n with
  | zero =>
    intro A B _ _ _ _
    rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    have h : A = univ := eq_univ_of_forall (fun y => Subsingleton.elim x y ▸ hx)
    simp [h]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have he : Monotone e := by
      intro x y h
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_le_iff,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact h
    have h := (measurePreserving_piFinSuccAbove μ 0).symm
    intro A B hA hB a b
    have p := associated_prod (μ 0) _ (ih (fun j => μ ((0 : Fin (n+1)).succAbove j)))
      (e ⁻¹' A) (e ⁻¹' B) (hA.preimage e.measurable) (hB.preimage e.measurable)
      (fun _ _ l => a (he l)) (fun _ _ l => b (he l))
    rw [← preimage_inter] at p
    unfold Measure.real at *
    rw [← h.map_eq, Measure.map_apply h.measurable hA, Measure.map_apply h.measurable hB,
      Measure.map_apply h.measurable (hA.inter hB)]
    exact p

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Harris's inequality for two decreasing events of a finite independent
vector. No common marginal law or continuity is needed. -/
theorem harris_lower {n : ℕ} (X : Ω → Fin n → ℝ)
    (hm : Measurable X) (hi : iIndepFun (fun i ω => X ω i) μ)
    {A B : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (a : IsLowerSet A) (b : IsLowerSet B) :
    μ.real (X ⁻¹' A) * μ.real (X ⁻¹' B) ≤ μ.real (X ⁻¹' (A ∩ B)) := by
  have hx (i : Fin n) : Measurable (fun ω => X ω i) := (measurable_pi_apply i).comp hm
  have h := associated_pi (fun i => μ.map (fun ω => X ω i)) A B hA hB a b
  have he : μ.map X = Measure.pi (fun i => μ.map (fun ω => X ω i)) :=
    hi.map_fun_eq_pi_map (fun i => (hx i).aemeasurable)
  unfold Measure.real at *
  rwa [← he, Measure.map_apply hm hA, Measure.map_apply hm hB,
    Measure.map_apply hm (hA.inter hB)] at h

/-- The scale block A and low endpoint B are lower events of the copied
scale increments. C is a test of the independent copied information vector.
The stronger full-walk survival event S implies A. -/
theorem endpoint_joint {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (X : Ω → Fin n → ℝ) (Z : Ω → Y)
    (hm : Measurable X) (hi : iIndepFun (fun i ω => X ω i) μ) (hz : IndepFun X Z μ)
    {A B : Set (Fin n → ℝ)} {C : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (a : IsLowerSet A) (b : IsLowerSet B)
    {S E : Set Ω} (hs : S ⊆ X ⁻¹' A) (he : (X ⁻¹' (A ∩ B)) ∩ (Z ⁻¹' C) ⊆ E)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hb : p ≤ μ.real (X ⁻¹' B)) (hc : q ≤ μ.real (Z ⁻¹' C)) :
    (p * q) * μ.real S ≤ μ.real E := by
  refine le_trans ?_ (measureReal_mono he)
  have ht : μ.real ((X ⁻¹' (A ∩ B)) ∩ (Z ⁻¹' C)) =
      μ.real (X ⁻¹' (A ∩ B)) * μ.real (Z ⁻¹' C) := by
    rw [Measure.real, hz.measure_inter_preimage_eq_mul _ _ (hA.inter hB) hC,
      ENNReal.toReal_mul]
    rfl
  rw [ht, mul_comm (p * q), ← mul_assoc]
  exact mul_le_mul ((mul_le_mul (measureReal_mono hs) hb hp.le measureReal_nonneg).trans
    (harris_lower μ X hm hi hA hB a b)) hc hq.le measureReal_nonneg

end Lacunary
