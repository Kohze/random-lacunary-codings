import CutEnergy
import ClassBounds
import Mathlib.Algebra.BigOperators.Intervals

open Finset Real
noncomputable section
namespace Irregular

variable {A U : Type*} {f : U → ℝ} {L : U → ℕ → A → ℝ}

theorem cut_nonneg (s t : ℕ) (b : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u)
    (hn : ∀ u, ∀ j ∈ Icc s t, ∀ a, 0 ≤ L u j a) (z : U × (ℕ → A)) :
    0 ≤ cutDensity f L s t b z := by
  unfold cutDensity
  by_cases h : z ∈ survived L s t b
  · rw [Set.indicator_of_mem h]
    exact mul_nonneg (hf _) (prod_nonneg fun j hj => hn _ j hj _)
  rw [Set.indicator_of_notMem h]

theorem cut_first (s : ℕ) (b : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u)
    (hn : ∀ u a, 0 ≤ L u s a) {D : ℝ} (hd : ∀ u a, L u s a ≤ D) (z : U × (ℕ → A)) :
    cutDensity f L s s b z ≤ D * f z.1 := by
  unfold cutDensity
  by_cases h : z ∈ survived L s s b
  · rw [Set.indicator_of_mem h]
    simp only [through,testLikelihood,Icc_self,prod_singleton]
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left (hd _ _) (hf _)
  rw [Set.indicator_of_notMem h]
  exact mul_nonneg ((hn z.1 (z.2 s)).trans (hd _ _)) (hf _)

/-- A rejected path cannot re-enter at a later prefix. -/
theorem cut_update {s t : ℕ} (hst : s ≤ t) (b : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u)
    (hn : ∀ u, ∀ j ∈ Icc s (t+1), ∀ a, 0 ≤ L u j a) (z : U × (ℕ → A)) :
    cutDensity f L s (t+1) b z ≤ cutDensity f L s t b z * L z.1 (t+1) (z.2 (t+1)) := by
  have hsub : Icc s t ⊆ Icc s (t+1) := Icc_subset_Icc le_rfl (Nat.le_succ _)
  by_cases h : z ∈ survived L s (t+1) b
  · have h' : z ∈ survived L s t b := fun j hj => h j (hsub hj)
    rw [cutDensity,cutDensity,Set.indicator_of_mem h,Set.indicator_of_mem h']
    unfold through testLikelihood
    rw [prod_Icc_succ_top (hst.trans (Nat.le_succ t)),mul_assoc]
  rw [cutDensity,Set.indicator_of_notMem h]
  exact mul_nonneg (cut_nonneg s t b hf (L:=L) (fun u j hj => hn u j (hsub hj)) z)
    (hn _ _ (mem_Icc.mpr ⟨hst.trans (Nat.le_succ t),le_rfl⟩) _)

/-- The actual budget test is independent of the eventual class. -/
def budgetCap (V : ℕ → ℝ) (B : ℝ) (j : ℕ) := V j-B-(j:ℝ)^(1/3:ℝ)

/-- Class before taking its positive part. Paths with a zero factor have
    zero mass and their formal class assignment is immaterial. -/
def finalClass (L : U → ℕ → A → ℝ) {s t : ℕ} (hst : s ≤ t)
    (V : ℕ → ℝ) (G : ℝ) (r : ℤ) : Set (U × (ℕ → A)) :=
  {z | ⌈(Icc s t).sup' (nonempty_Icc.mpr hst) (fun j =>
    (∑ i ∈ Icc s j, log (L z.1 i (z.2 i))) - max (V j-G) 0)⌉ = r}

/-- A further selection of the actual terminal class is dominated by the
    density computed with both caps fixed from the start of the block. -/
theorem cut_final_class {s t : ℕ} (hst : s ≤ t) (V : ℕ → ℝ) (G B : ℝ) (r : ℤ)
    (hf : ∀ u, 0 ≤ f u) (hn : ∀ u, ∀ j ∈ Icc s t, ∀ a, 0 ≤ L u j a)
    {E : Set (U × (ℕ → A))} (hE : E ⊆ finalClass L hst V G r) (z : U × (ℕ → A)) :
    E.indicator (cutDensity f L s t (budgetCap V B)) z ≤
      cutDensity f L s t (prefixCap V G B r) z := by
  have hpos := cut_nonneg s t (prefixCap V G B r) hf hn z
  by_cases he : z ∈ E
  · rw [Set.indicator_of_mem he]
    by_cases hs : z ∈ survived L s t (budgetCap V B)
    · rw [cutDensity,Set.indicator_of_mem hs]
      by_cases hp : ∀ i ∈ Icc s t, 0 < L z.1 i (z.2 i)
      · have hb := (survived_iff hp).mp hs
        have hm := hE he
        let w := fun j => (∑ i ∈ Icc s j, log (L z.1 i (z.2 i))) - max (V j-G) 0
        change ⌈(Icc s t).sup' (nonempty_Icc.mpr hst) w⌉ = r at hm
        have hd : z ∈ survived L s t (prefixCap V G B r) := by
          apply (cap_iff V G B r hp).mpr
          intro j hj
          constructor
          · have h := hb j hj
            unfold budgetCap at h
            linarith
          · change w j ≤ (r:ℝ)
            rw [← hm]
            exact (le_sup' w hj).trans (Int.le_ceil _)
        rw [cutDensity,Set.indicator_of_mem hd]
      push Not at hp
      obtain ⟨i,hi,hzero⟩ := hp
      have hth : through L s t z = 0 :=
        prod_eq_zero hi (le_antisymm hzero (hn _ _ hi _))
      rw [hth,mul_zero]
      exact hpos
    rw [cutDensity,Set.indicator_of_notMem hs]
    exact hpos
  rw [Set.indicator_of_notMem he]
  exact hpos

end Irregular
