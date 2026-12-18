import FilterCap
import ResetSeries

open Real Filter Finset
noncomputable section
namespace Irregular

/-- The step from n to n+1 costs at most a factor of two in relative
length. Every retained block thus pays a fixed logarithmic increment. -/
private lemma log_reset_step (q : Resets) {j k : ℕ} (hj : j ∈ longBlocks q k) :
    q.δ/2 ≤ log (q.s (j+1):ℝ) - log (q.s j:ℝ) := by
  have hp : 0 < (q.s j:ℝ) := Nat.cast_pos.mpr (block_bounds q j).1
  have hn : 1 ≤ (lastDate q j:ℝ) := by
    exact_mod_cast (block_bounds q j).1.trans_le (block_bounds q j).2
  have he : (q.s (j+1):ℝ) = (lastDate q j:ℝ)+1 := by
    rw [lastDate,Nat.cast_sub (block_bounds q (j+1)).1,Nat.cast_one,sub_add_cancel]
  have hq : 0 < (q.s (j+1):ℝ) := Nat.cast_pos.mpr (block_bounds q (j+1)).1
  have hu : (q.s j:ℝ)/q.s (j+1) ≤ 1 - q.δ/2 := by
    rw [div_le_iff₀ hq,he]
    linarith only [(mem_filter.mp hj).2,mul_le_mul_of_nonneg_left hn q.pos.le]
  have ht := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at ht
  linarith

/-- A count for all reset indices, even if the current block has no
eligible terminal window. -/
theorem long_card_log (q : Resets) (k : ℕ) :
    ((longBlocks q k).card:ℝ) ≤ (2/q.δ)*log (2+(q.s k:ℝ)) := by
  let f (j : ℕ) := log (q.s j:ℝ)
  have hm : Monotone f := fun i j hij => Real.log_le_log
    (Nat.cast_pos.mpr (block_bounds q i).1) (Nat.cast_le.mpr (q.mono.monotone hij))
  have hh : ((longBlocks q k).card:ℝ) * (q.δ/2) ≤ log (2+(q.s k:ℝ)) := by
    calc
      _ = ∑ _j ∈ longBlocks q k, q.δ/2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ longBlocks q k, (f (j+1)-f j) :=
        sum_le_sum fun _ hj => log_reset_step q hj
      _ ≤ ∑ j ∈ range k, (f (j+1)-f j) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun j _ _ => sub_nonneg.mpr (hm (Nat.le_succ j)))
      _ = f k - f 0 := sum_range_sub f k
      _ ≤ f k := sub_le_self _ (Real.log_nonneg (by exact_mod_cast q.first))
      _ ≤ _ := Real.log_le_log (Nat.cast_pos.mpr (block_bounds q k).1) (by linarith)
  rw [div_mul_eq_mul_div,le_div_iff₀ q.pos]
  linarith

private lemma one_long_cost (q : Resets) (F : ℕ → ℕ → ℝ) (S V : ℕ → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hV : ∀ t, |V t-S t| ≤ D * log (2+(t:ℝ)))
    (G : ℕ → ℝ) {j k : ℕ} (hj : j ∈ longBlocks q k) :
    roundedGain (blockWindow q j) (F j) V (G j) ≤
      profit (blockWindow q j) (F j) S (G j) + (1+D*log (2+(q.s k:ℝ))) := by
  have he : |profit (blockWindow q j) (F j) V (G j) - profit (blockWindow q j) (F j) S (G j)| ≤
      D*log (2+(q.s k:ℝ)) := by
    apply profit_stable
    intro t ht
    have hu := (mem_Icc.mp ht).2.trans (block_order q (mem_range.mp (mem_filter.mp hj).1)).le
    rw [sub_self,abs_zero,zero_add,sub_sub_sub_cancel_right]
    exact (hV t).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (add_le_add_right (Nat.cast_le.mpr hu) _)) hD)
  linarith only [(abs_le.mp he).2,(abs_le.mp
    (rounding_error (blockWindow q j) (F j) V (G j))).2]

private lemma short_budget (q : Resets) (R : ℕ → ℝ)
    (hshort : ∀ᶠ j : ℕ in atTop, q.δ*(lastDate q j:ℝ) >
      (lastDate q j:ℝ)+1-q.s j → R j = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, (∑ j ∈ range k, R j) ≤ (∑ j ∈ longBlocks q k, R j) + B := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hshort
  refine ⟨∑ j ∈ range m, |R j|,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro k
  let P := fun j : ℕ => q.δ * (lastDate q j:ℝ) ≤ (lastDate q j:ℝ)+1-q.s j
  let T := (range k).filter (fun j => ¬ P j)
  have he : (∑ j ∈ T.filter (fun j => j < m), R j) = ∑ j ∈ T, R j := by
    apply sum_subset (filter_subset _ _)
    intro j hj hg
    have h : m ≤ j := le_of_not_gt (fun hl => hg (mem_filter.mpr ⟨hj,hl⟩))
    exact hm j h (lt_of_not_ge (mem_filter.mp hj).2)
  rw [← sum_filter_add_sum_filter_not (range k) P R]
  refine add_le_add le_rfl ?_
  change (∑ j ∈ T, R j) ≤ _
  rw [← he]
  refine (sum_le_sum fun j _ => le_abs_self (R j)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hj => mem_range.mpr (mem_filter.mp hj).2) (fun _ _ _ => abs_nonneg _)

/-- The finite prefix of exceptional short blocks is paid for once.
Later rounding and scale errors are charged only to long blocks. -/
theorem long_budget (q : Resets) (F : ℕ → ℕ → ℝ) (S V : ℕ → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hV : ∀ t, |V t-S t| ≤ D * log (2+(t:ℝ)))
    (hshort : ∀ᶠ k : ℕ in atTop, q.δ*(lastDate q k:ℝ) > (lastDate q k:ℝ)+1-q.s k →
      roundedGain (blockWindow q k) (F k) V (q.g (lastDate q k+1)) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      budget (blockWindow q) F V (fun j => q.g (lastDate q j+1)) k ≤
      (∑ j ∈ longBlocks q k, profit (blockWindow q j) (F j) S (q.g (lastDate q j+1))) +
        C * (log (2+(q.s k:ℝ)))^2 := by
  let G := fun j => q.g (lastDate q j+1)
  let R := fun j => roundedGain (blockWindow q j) (F j) V (G j)
  obtain ⟨B,hB,h⟩ := short_budget q R hshort
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hq := q.pos
  refine ⟨B / (log 2)^2 + (2/q.δ)*(1/log 2+D),by positivity,?_⟩
  intro k
  let L := log (2+(q.s k:ℝ))
  have hl : log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (q.s k)])
  have hl' := hp.trans_le hl
  have hu := sum_le_sum (s := longBlocks q k) (fun _ hj => one_long_cost q F S V hD hV G hj)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  refine ((h k).trans (add_le_add hu le_rfl)).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hb : B ≤ B / (log 2)^2 * L^2 := by
    have hf := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl 2)
      (show 0 ≤ B/(log 2)^2 by positivity)
    rwa [div_mul_cancel₀ _ (by positivity : (log 2)^2 ≠ 0)] at hf
  have hg : 1+D*L ≤ (1/log 2+D)*L := by
    rw [add_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add ((one_le_div hp).mpr hl) le_rfl
  have hw := mul_le_mul (long_card_log q k) hg
    (show 0 ≤ 1+D*L by positivity) (show 0 ≤ (2/q.δ)*L by positivity)
  unfold L at hb hw
  linarith only [hb,hw]

end Irregular
