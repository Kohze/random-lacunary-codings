import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.MeasuredSets
import SuffixAC
open MeasureTheory MeasurableSpace
open scoped ENNReal symmDiff

noncomputable section
namespace Lacunary

private lemma sym_bound {X : Type*} [MeasurableSpace X] (Q : Measure X) (s t : Set X) :
    Q s ≤ Q t + Q (t ∆ s) := by
  refine le_trans (measure_mono ?_) (measure_union_le t (t ∆ s))
  intro x hx
  by_cases h : x ∈ t
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨hx,h⟩)

/-- The discrepancy on arbitrary record events is controlled by one
uniform bound on cylinders, with no change of constant. -/
theorem cylinder_variation {A : Type*} [MeasurableSpace A] (Q P : Measure (ℕ → A))
    [IsFiniteMeasure Q] [IsFiniteMeasure P] (b : ℝ≥0∞)
    (h : ∀ t ∈ measurableCylinders (fun _ : ℕ => A), Q t ≤ P t + b) :
    eventVariation Q P ≤ b := by
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  rw [tsub_le_iff_right, add_comm]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hr : IsSetRing (measurableCylinders (fun _ : ℕ => A)) := isSetRing_measurableCylinders
  have hc : ∃ D : Set (Set (ℕ → A)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ℕ => A) ∧ (Q + P) (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _), ?_⟩
    simp
  obtain ⟨t,ht,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing hr hc
    generateFrom_measurableCylinders.symm hs (ENNReal.coe_pos.mpr hε)
  rw [Measure.add_apply] at he
  have hp := sym_bound P t s
  rw [symmDiff_comm s t] at hp
  calc
    Q s ≤ Q t + Q (t ∆ s) := sym_bound Q s t
    _ ≤ (P s + P (t ∆ s) + b) + Q (t ∆ s) :=
      add_le_add_left ((h t ht).trans (add_le_add_left hp b)) _
    _ = P s + b + (Q (t ∆ s) + P (t ∆ s)) := by ac_rfl
    _ ≤ P s + b + ε := add_le_add_right he.le _

end Lacunary
