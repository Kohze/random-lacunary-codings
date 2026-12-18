import MaskScore
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring

open Finset Real
noncomputable section
namespace Irregular

/-- Integer reported after the online class is closed, then clipped at zero. -/
def roundedGain (W : Window) (F S : ℕ → ℝ) (G : ℝ) : ℝ :=
  ((max (⌈peak W (fun t => net (F t) (S t) G)⌉ : ℤ) 0 : ℤ) : ℝ)

/-- Upper rounding costs at most one unit per stored class. -/
theorem rounding_error (W : Window) (F S : ℕ → ℝ) (G : ℝ) :
    |roundedGain W F S G - profit W F S G| ≤ 1 := by
  unfold roundedGain profit
  rw [Int.cast_max, Int.cast_zero]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  generalize peak W _ = x
  have h : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
  have h' : (⌈x⌉ : ℝ) < x + 1 := Int.ceil_lt_add_one x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Prefix sum of the stored integers at the start of a block. -/
def budget (W : ℕ → Window) (F : ℕ → ℕ → ℝ) (S G : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, roundedGain (W j) (F j) S (G j)

/-- Propagate the negative margin from tested long prefixes to all prefixes.
    The boundary B k is the allowance at the start of block k.  Use
    B k = γ s_k + C, and take the error allowance to be t^(1/3). -/
theorem cap_propagation (W : ℕ → Window) (F : ℕ → ℕ → ℝ)
    (S G B m : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (a : ℕ)
    (ha : budget W F S G a ≤ B a)
    (hB : Monotone B) (hG : ∀ k ≥ a, G k ≤ B (k+1))
    (hm : ∀ k ≥ a, ∀ t ∈ (W k).times, 1 ≤ m t)
    (hlong : ∀ k ≥ a, ∀ t ∈ (W k).times, eligible k t →
        budget W F S G k + (F k t - S t) ≤ - m t)
    (hshort : ∀ k ≥ a, ∀ t ∈ (W k).times, ¬eligible k t →
        B k + (F k t - S t) ≤ - m t) :
    ∀ k ≥ a, budget W F S G k ≤ B k ∧
      ∀ t ∈ (W k).times, budget W F S G k + (F k t - S t) ≤ -m t := by
  have step (k : ℕ) (hk : a ≤ k) (h : budget W F S G k ≤ B k)
      (t : ℕ) (ht : t ∈ (W k).times) :
      budget W F S G k + (F k t - S t) ≤ -m t := by
    by_cases he : eligible k t
    · exact hlong k hk t ht he
    · exact (add_le_add_left h _).trans (hshort k hk t ht he)
  intro k hk
  suffices h : budget W F S G k ≤ B k from ⟨h,step k hk h⟩
  induction k, hk using Nat.le_induction with
  | base => exact ha
  | succ k hk ih =>
    have hw := peak_witness (W k) (fun t => net (F k t) (S t) (G k))
    obtain ⟨u,hu,he⟩ := hw
    have h1 := step k hk ih u hu
    have h2 := hm k hk u hu
    have h3 := hG k hk
    have h4 := hB (Nat.le_succ k)
    have h5 := min_le_right (F k u) (F k u - S u + G k)
    rw [← net_eq_min] at h5
    have h6 := Int.ceil_lt_add_one (net (F k u) (S u) (G k))
    rw [budget, sum_range_succ]
    change budget W F S G k + roundedGain (W k) (F k) S (G k) ≤ _
    unfold roundedGain
    rw [Int.cast_max, Int.cast_zero, he, add_max]
    exact max_le (by linarith) (by linarith)

/-- The filter can use the minimum of the low scale L² contraction and
    high scale Plancherel factors. This gives precisely the inner clip. -/
theorem filter_factor (s g : ℝ) :
    min 1 (exp (g-s)) = exp (-max (s-g) 0) := by
  rcases le_total s g with h|h
  · rw [max_eq_right (by linarith : s - g ≤ 0), neg_zero, exp_zero,
      min_eq_left (one_le_exp_iff.mpr (by linarith))]
  · rw [max_eq_left (by linarith : 0 ≤ s - g), neg_sub,
      min_eq_right (exp_le_one_iff.mpr (by linarith))]

/-- One-copy estimate after truncation. A zero likelihood path is admissible.
    L and H are the uncut and surviving likelihoods. -/
theorem one_copy {s g r L H : ℝ} (hp : 0 ≤ H) (hs : H ≤ L)
    (hc : H ≤ exp (r + max (s-g) 0)) :
    min 1 (exp (g-s)) * H^2 ≤ exp r * L := by
  rw [filter_factor, sq, ← mul_assoc]
  have hm := mul_le_mul_of_nonneg_left hc (exp_pos (-max (s-g) 0)).le
  rw [← exp_add, show -max (s-g) 0 + (r + max (s-g) 0) = r by linarith] at hm
  exact mul_le_mul hm hs hp (exp_pos _).le

end Irregular
