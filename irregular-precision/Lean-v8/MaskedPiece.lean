import PieceGrid
import ResetSeries

open Finset
open scoped Classical
noncomputable section
namespace Irregular

variable {Ω : Type*}

/-- The information sum with zeros at all unobserved dates. -/
def maskedSum (Y : ℕ → Ω → ℝ) (O : Set ℕ) (ω : Ω) (t : ℕ) :=
  ∑ j ∈ (Icc 1 t).filter (fun j => j ∈ O), Y j ω

@[simp] theorem observationCount_univ (t : ℕ) : observationCount Set.univ t = t := by
  simp [observationCount, Nat.card_Icc]

@[simp] theorem maskedSum_univ (Y : ℕ → Ω → ℝ) (ω : Ω) (t : ℕ) :
    maskedSum Y Set.univ ω t = ∑ j ∈ Icc 1 t, Y j ω := by
  simp [maskedSum]

theorem masked_increment (Y : ℕ → Ω → ℝ) (O : Set ℕ) (ω : Ω) (I : ℝ)
    {s t : ℕ} (hst : s ≤ t) :
    (maskedSum Y O ω t - I * observationCount O t) -
      (maskedSum Y O ω s - I * observationCount O s) =
    ∑ j ∈ (Ioc s t).filter (fun j => j ∈ O), (Y j ω - I) := by
  let F := fun n : ℕ => (Icc 1 n).filter (fun j => j ∈ O)
  have hsub : F s ⊆ F t := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h₁).1,(mem_Icc.mp h₁).2.trans hst⟩,h₂⟩
  have he : (Ioc s t).filter (fun j => j ∈ O) = F t \ F s := by
    ext j
    simp only [F, mem_filter, mem_Ioc, mem_sdiff, mem_Icc]
    by_cases h : j ∈ O
    · simp only [h, and_true]
      omega
    · simp [h]
  have hf (n : ℕ) : maskedSum Y O ω n - I * observationCount O n =
      ∑ j ∈ F n, (Y j ω - I) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm I]
    rfl
  rw [he, sum_sdiff_eq_sub hsub, hf t, hf s]

/-- Each local fluctuation charges precisely the observed dates after the
    piece boundary, with no contribution from the boundary itself. -/
theorem masked_piece_oscillation (Y : ℕ → Ω → ℝ) (O : Set ℕ) (ω : Ω) (I : ℝ)
    {l t : ℕ} (ht : 2^l ≤ t) :
    oscillation (fun k => maskedSum Y O ω k - I * observationCount O k) l t =
      ∑ j ∈ (Ioc (pieceBase l t) t).filter (fun j => j ∈ O), (Y j ω - I) :=
  masked_increment Y O ω I (piece_base_bounds ht).2.1

theorem masked_piece_card (O : Set ℕ) {l t : ℕ} (ht : 2^l ≤ t) :
    (((Ioc (pieceBase l t) t).filter (fun j => j ∈ O)).card : ℝ) ≤
      2 * (2:ℝ)^((l:ℝ)*(17/20)) := by
  refine le_trans ?_ (piece_length_bounds l).2
  apply Nat.cast_le.mpr
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Ioc]
  exact (piece_base_bounds ht).2.2.le

end Irregular
