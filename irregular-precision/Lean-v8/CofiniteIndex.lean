import Mathlib.Analysis.PSeries

open Filter
namespace Irregular

variable {ι : Type*} {S : Set ι}

/-- If only finitely many tests survive deletion of a finite prefix,
    the original family of tests was finite. -/
theorem finite_of_finite_compl (h : (Sᶜ).Finite) (hs : S.Finite) : Finite ι := by
  apply Set.finite_univ_iff.mp
  simpa only [Set.union_compl_self] using hs.union h

theorem nonempty_nat_equiv [Countable ι] (hs : S.Infinite) : Nonempty (ℕ ≃ ↥S) := by
  let _ := hs.to_subtype
  exact nonempty_equiv_of_countable

/-- The sum is unconditional, so any bijective enumeration of surviving tests works. -/
theorem summable_cofinite_index (h : (Sᶜ).Finite) (e : ℕ ≃ ↥S) (f : ι → ℝ) :
    Summable f ↔ Summable (fun i => f (e i).val) := by
  let _ := h.fintype
  have ht : Summable (fun a : ↥(Sᶜ) => f a.val) := (hasSum_fintype _).summable
  rw [← summable_subtype_and_compl (s := S), and_iff_left ht]
  exact (e.summable_iff (f := fun a : S => f a.val)).symm

theorem eventually_cofinite_index (h : (Sᶜ).Finite) (e : ℕ ≃ ↥S) (P : ι → Prop) :
    (∀ᶠ a in cofinite, P a) ↔ (∀ᶠ i in atTop, P (e i).val) := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite, eventually_cofinite]
  let g : ℕ → ι := fun i => (e i).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  constructor
  · intro hp
    exact hp.preimage hg.injOn
  · intro hp
    apply (h.union (hp.image g)).subset
    intro a ha
    by_cases hs : a ∈ S
    · obtain ⟨i, hi⟩ := e.surjective ⟨a, hs⟩
      exact Or.inr ⟨i, by change ¬ P (e i).val; rw [hi]; exact ha,
        by unfold g; rw [hi]⟩
    · exact Or.inl hs

theorem frequently_cofinite_index (h : (Sᶜ).Finite) (e : ℕ ≃ ↥S) (P : ι → Prop) :
    (∃ᶠ a in cofinite, P a) ↔ (∃ᶠ i in atTop, P (e i).val) :=
  not_congr (eventually_cofinite_index h e (fun a => ¬ P a))

end Irregular
