import Cube
import ClockTest
import ScoreSlope

open Finset Real MeasureTheory
noncomputable section
namespace Irregular
variable {R : ℕ}

/-- Even coordinates encode the information noise and odd coordinates the
scale noise. Both streams stop after R increments. -/
def streamPrefix (z : ℕ) (x : Fin (2*R) → ℝ) (t : ℕ) :=
  ∑ i : Fin (2*R), if i.val < 2*t ∧ i.val % 2 = z then x i else 0

def streamTrace (P : Calendar) (N : ℕ → ℕ) (I a τ : ℝ)
    (B S : ℕ → ℝ) (x : Fin (2*R) → ℝ) :=
  clockTrace P N I a (fun t => B t + streamPrefix 0 x t)
    (fun t => S t + τ * streamPrefix 1 x t)

def streamLevel (P : Calendar) (N : ℕ → ℕ) (I a τ b σ : ℝ)
    (B S : ℕ → ℝ) (x : Fin (2*R) → ℝ) :=
  (b - value P.test (streamTrace P N I a τ B S x)) / σ

def streamBlockCost (t : ℕ) (a τ : ℝ) (i : Fin (2*R)) :=
  (2*|a|+|τ|) * (if i.val < 2*t then (1:ℝ) else 0)

def streamCost (P : Calendar) (n : ℕ → ℕ) (a τ σ : ℝ) (i : Fin (2*R)) :=
  scoreSlope P.test.K (fun k => streamBlockCost (n k) a τ) (streamBlockCost R a τ) i / σ

theorem stream_cost_nonneg (P : Calendar) (n : ℕ → ℕ) (a τ : ℝ)
    {σ : ℝ} (hs : 0 < σ) (i : Fin (2*R)) :
    0 ≤ streamCost P n a τ σ i := by
  have hh (t : ℕ) : 0 ≤ streamBlockCost t a τ i := by
    unfold streamBlockCost
    split <;> positivity
  exact div_nonneg (add_nonneg (sum_nonneg fun k _ => hh (n k)) (hh R)) hs.le

private lemma prefix_change (z t m : ℕ) (i : Fin (2*R)) (x y : Fin (2*R) → ℝ)
    (h : ∀ k, k ≠ i → x k = y k) (ht : t ≤ m ∨ m = R) :
    |streamPrefix z x t - streamPrefix z y t| ≤
      (if i.val < 2*m then (1:ℝ) else 0) * |x i-y i| := by
  unfold streamPrefix
  rw [← sum_sub_distrib, sum_eq_single i]
  · by_cases hp : i.val < 2*t ∧ i.val % 2 = z
    · have hi : i.val < 2*m := by omega
      simp [hp,hi]
    · simp only [ite_eq_right hp, sub_self, abs_zero]
      split <;> positivity
  · intro j _ hj
    rw [h j hj, sub_self]
  · simp


private lemma stream_diff (N : ℕ → ℕ) (I a τ : ℝ) (B S : ℕ → ℝ)
    (i : Fin (2*R)) (x y : Fin (2*R) → ℝ) (h : ∀ k, k ≠ i → x k = y k)
    (s t m : ℕ) (hs : N s ≤ m ∨ m = R) (ht : N t ≤ m ∨ m = R)
    (hl : t ≤ m ∨ m = R) :
    let O := fun u j => observed N I a (fun r => B r + streamPrefix 0 u r) j
    |(O x t - O x s) - (O y t - O y s)| +
      |(S t + τ * streamPrefix 1 x t) - (S t + τ * streamPrefix 1 y t)| ≤
        streamBlockCost m a τ i * |x i-y i| := by
  intro O
  let δ := (if i.val < 2*m then (1:ℝ) else 0) * |x i-y i|
  have ho (j : ℕ) (hj : N j ≤ m ∨ m = R) : |O x j - O y j| ≤ |a| * δ := by
    unfold O observed
    rw [add_sub_add_left_eq_sub, ← mul_sub, add_sub_add_left_eq_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (prefix_change _ _ _ i x y h hj) (abs_nonneg _)
  rw [sub_sub_sub_comm, add_sub_add_left_eq_sub, ← mul_sub, abs_mul τ]
  refine (add_le_add ((abs_sub _ _).trans (add_le_add (ho t ht) (ho s hs)))
    (mul_le_mul_of_nonneg_left (prefix_change 1 t _ i x y h hl) (abs_nonneg τ))).trans_eq ?_
  unfold streamBlockCost δ
  ring

theorem stream_axis_lip (P : Calendar) (N n : ℕ → ℕ) (I a τ b : ℝ)
    {σ : ℝ} (hs : 0 < σ) (B S : ℕ → ℝ) (hN : ∀ t, N t ≤ t)
    (hn : ∀ k ∈ P.test.K, P.prev k ≤ n k ∧ ∀ t ∈ (P.test.W k).times, t ≤ n k) :
    AxisLip (n := 2*R) (streamLevel P N I a τ b σ B S) (streamCost P n a τ σ) := by
  intro i x y h
  unfold streamLevel streamCost
  rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos hs, abs_sub_comm,
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hs.le
  apply score_change_of_slopes
  · intro k hk t ht
    obtain ⟨hp,hw⟩ := hn k hk
    exact stream_diff N I a τ B S i x y h (P.prev k) t (n k)
      (.inl ((hN _).trans hp)) (.inl ((hN _).trans (hw t ht))) (.inl (hw t ht))
  · intro t _
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (stream_diff N I a τ B S i x y h P.start t R
      (.inr rfl) (.inr rfl) (.inr rfl))

theorem measurable_stream_level {Ω : Type*} [MeasurableSpace Ω]
    (P : Calendar) (N : ℕ → ℕ) (I a τ b σ : ℝ)
    (B S : Ω → ℕ → ℝ) (X : Ω → Fin (2*R) → ℝ)
    (hB : ∀ t, Measurable fun ω => B ω t)
    (hS : ∀ t, Measurable fun ω => S ω t) (hX : Measurable X) :
    Measurable fun ω => streamLevel P N I a τ b σ (B ω) (S ω) (X ω) := by
  have hp (z t : ℕ) : Measurable fun ω => streamPrefix z (X ω) t := by
    unfold streamPrefix
    apply Finset.measurable_fun_sum
    intro i _
    by_cases hi : i.val < 2*t ∧ i.val % 2 = z
    · simpa [hi,Function.comp_def] using (measurable_pi_apply i).comp hX
    · simp only [ite_eq_right hi]
      exact measurable_const
  exact (measurable_const.sub (measurable_clock_value P N I a
    (fun ω t => B ω t + streamPrefix 0 (X ω) t)
    (fun ω t => S ω t + τ * streamPrefix 1 (X ω) t)
    (fun t => (hB t).add (hp 0 t))
    (fun t => (hS t).add (measurable_const.mul (hp 1 t))))).div_const _

private theorem stream_block_norm (t : ℕ) (a τ : ℝ) :
    slopeNorm univ (streamBlockCost (R := R) t a τ) ≤
      ((2*|a|+|τ|)*√2) * √(min (t:ℝ) R) := by
  rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply slopeNorm_of_support _ _ (by positivity)
  · intro i _
    unfold streamBlockCost
    split
    · rw [mul_one, abs_of_nonneg (by positivity)]
    · rw [mul_zero,abs_zero]
      positivity
  · let A := univ.filter fun i : Fin (2*R) => streamBlockCost t a τ i ≠ 0
    have hcard : A.card ≤ (range (2 * min t R)).card := by
      refine card_le_card_of_injOn Fin.val ?_ (fun i _ j _ he => Fin.ext he)
      intro i hi
      have hp := (mem_filter.mp hi).2
      have hl : i.val < 2*t := by
        by_contra h
        simp [streamBlockCost,h] at hp
      apply mem_range.mpr
      omega
    rw [card_range] at hcard
    have hb : (A.card : ℝ) ≤ ((2 * min t R : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    rw [Nat.cast_mul, Nat.cast_min, Nat.cast_ofNat] at hb
    exact hb

theorem stream_slope_bound (P : Calendar) (n : ℕ → ℕ) (a τ : ℝ) (g : ℕ)
    {r c σ : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hr' : r < 1) (hc : 0 < c)
    (hsep : ∀ i ∈ P.test.K, ∀ k ∈ P.test.K, i < k → √(n i : ℝ) ≤ r * √(n k : ℝ))
    (hub : ∀ k ∈ P.test.K, (n k : ℝ) ≤ R * (2:ℝ)^g)
    (hσ : c * √((R:ℝ) * 2^g) ≤ σ) :
    slopeNorm univ (streamCost (R := R) P n a τ σ) ≤
      ((2*|a|+|τ|)*√2 * (2/(1-r)+1)/c) * ((1+(g:ℝ)) * (1/√2)^g) := by
  exact normalized_score_slope univ P.test.K (fun k => streamBlockCost (n k) a τ)
    (streamBlockCost R a τ) (fun k => (n k : ℝ)) g
    (Nat.cast_pos.mpr hR) hr hr' (by positivity) hc hsep hub hσ
    (fun k _ => stream_block_norm _ _ _) (by simpa using stream_block_norm (R := R) R a τ)

end Irregular
