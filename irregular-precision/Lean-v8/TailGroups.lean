import TailHeights
import SparseGroups

open Real Filter Finset
noncomputable section
namespace Irregular
variable {A : ℕ → ℝ} (q : HarmonicGroups A)

def lowHeight (i : ℕ) :=
  if q.level i = 0 then √(4*log (i:ℝ)) else height (i:ℝ) 0

def highHeight (i : ℕ) :=
  if q.level i = 0 then √(4*log (i:ℝ)) else height (i:ℝ) (q.level i)

theorem lowHeight_nonneg (i : ℕ) : 0 ≤ lowHeight q i := by
  unfold lowHeight height
  split <;> positivity

theorem highHeight_nonneg (i : ℕ) : 0 ≤ highHeight q i := by
  unfold highHeight height
  split <;> positivity

theorem level_le_log {i : ℕ} (h : q.level i ≠ 0) :
    (q.level i : ℝ) ≤ log (i:ℝ) := by
  have hm := (le_max_right _ _).trans (q.level_logsize h)
  have hn : q.level i ≤ 2^(q.level i-1) := by
    have hh := Nat.lt_two_pow_self (n := q.level i-1)
    omega
  exact le_trans (by exact_mod_cast hn) hm

private lemma outside_height (i : ℕ) : √(4*log (i:ℝ)) = 2 * √(log (i:ℝ)) := by
  rw [Real.sqrt_mul (by norm_num),show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem lowHeight_le (i : ℕ) : lowHeight q i ≤ 2 * √(log (i:ℝ)) := by
  unfold lowHeight
  split
  · exact (outside_height i).le
  · rename_i h
    have hg := (le_max_left _ _).trans (q.level_logsize h)
    exact height_le_twice_sqrt_log hg (by linarith)

theorem highHeight_le (i : ℕ) : highHeight q i ≤ 2 * √(log (i:ℝ)) := by
  unfold highHeight
  split
  · exact (outside_height i).le
  · rename_i h
    exact height_le_twice_sqrt_log ((le_max_left _ _).trans (q.level_logsize h))
      (level_le_log q h)

theorem height_gap (i : ℕ) :
    |highHeight q i - lowHeight q i| ≤ (q.level i : ℝ) / √(log (i:ℝ)) := by
  unfold lowHeight highHeight
  split
  · rw [sub_self, abs_zero]
    positivity
  · rename_i h
    exact height_shift_bound ((le_max_left _ _).trans (q.level_logsize h)) (by positivity)

theorem height_pair_eventually :
    ∀ᶠ i : ℕ in atTop, 1 ≤ lowHeight q i ∧ 1 ≤ highHeight q i := by
  have hlog : Tendsto (fun i : ℕ => log (i:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 2)] with i hi
  unfold lowHeight highHeight
  split
  · exact ⟨Real.one_le_sqrt.mpr (by linarith),Real.one_le_sqrt.mpr (by linarith)⟩
  · exact ⟨height_ge_one hi le_rfl,height_ge_one hi (by positivity)⟩

private lemma index_positive {i : ℕ} (h : 2 ≤ log (i:ℝ)) : (0:ℝ) < i := by
  by_cases hi : i = 0
  · simp [hi] at h
    norm_num at h
  · positivity

theorem lowHeight_group_mass (l : ℕ) :
    tailFloor ≤ ∑ i ∈ q.group l, normalTail (lowHeight q i) := by
  have hm := mul_le_mul_of_nonneg_left (q.low l) tailFloor_pos.le
  rw [mul_one,mul_sum] at hm
  refine hm.trans (sum_le_sum fun i hi => ?_)
  rw [lowHeight, q.level_of_mem hi, ite_eq_right (Nat.succ_ne_zero l), mul_one_div]
  have hg := (le_max_left _ _).trans (q.logsize l i hi)
  exact height_zero_lower (index_positive hg) hg

theorem lowHeight_not_summable :
    ¬ Summable fun i => normalTail (lowHeight q i) := by
  intro hs
  obtain ⟨n,hn⟩ := exists_nat_gt ((∑' i, normalTail (lowHeight q i)) / tailFloor)
  rw [div_lt_iff₀ tailFloor_pos] at hn
  have hd : Set.PairwiseDisjoint (↑(range n) : Set ℕ) q.group := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro k ha hb
    exact hij (Nat.succ.inj ((q.level_of_mem ha).symm.trans (q.level_of_mem hb)))
  have hu := hs.sum_le_tsum ((range n).biUnion q.group) (fun _ _ => normalTail_nonneg _)
  rw [sum_biUnion hd] at hu
  have hh := (sum_le_sum (s := range n) (fun l _ => lowHeight_group_mass q l)).trans hu
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  exact hn.not_ge hh

private def price (i : ℕ) :=
  if q.level i = 0 then (0:ℝ) else exp (-(q.level i : ℝ)) / (i:ℝ)

private theorem price_summable : Summable (price q) := by
  have hh := Real.summable_exp_neg_nat.mul_left (2:ℝ)
  refine summable_of_sum_le (c := ∑' j : ℕ, 2 * exp (-(j:ℝ))) ?_ ?_
  · intro i
    change 0 ≤ price q i
    unfold price
    split <;> positivity
  intro S
  have hs : ∀ i ∈ S, q.level i ∈ S.image q.level := fun _ hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hs (price q)]
  refine le_trans (sum_le_sum ?_) (hh.sum_le_tsum (S.image q.level) (fun _ _ => by positivity))
  intro j _
  cases j with
  | zero =>
    rw [sum_eq_zero (fun i hi => by simp [price,(mem_filter.mp hi).2])]
    positivity
  | succ l =>
    let T := S.filter (fun i => q.level i = l+1)
    have ht : T ⊆ q.group l := by
      intro i hi
      exact (q.level_eq_succ_iff i l).mp (mem_filter.mp hi).2
    have hu : (∑ i ∈ T, 1/(i:ℝ)) ≤ 2 :=
      (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)).trans (q.high l)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [price,(mem_filter.mp hi).2,ite_eq_right (Nat.succ_ne_zero _)]
    ring

theorem highHeight_summable :
    Summable fun i => normalTail (highHeight q i) := by
  have hs : Summable fun i : ℕ => 1/(i:ℝ)^2 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually ((hs.add (price_summable q)).mul_left tailLead) ?_
  rw [Nat.cofinite_eq_atTop]
  have hlog : Tendsto (fun i : ℕ => log (i:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 2)] with i hi
  rw [Real.norm_of_nonneg (normalTail_nonneg _)]
  have hp := index_positive hi
  unfold highHeight price
  split
  · rw [add_zero,mul_one_div]
    exact outside_tail_upper hp hi
  · rw [mul_add,← mul_div_assoc tailLead (exp _)]
    have hc := tailLead_pos
    exact le_add_of_nonneg_of_le (by positivity) (height_tail_upper hp hi (Nat.cast_nonneg (q.level i)))

end Irregular
