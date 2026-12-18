import FilterCap
import ResetBlocks

open Finset Filter Real
noncomputable section
namespace Irregular

/-- Propagate the excess fixed at the first good block. A short prefix
    is allowed to carry the whole excess C forward. Its one-unit deficit
    already pays for rounding, whether or not the block is long. -/
theorem cap_budget_excess (q : Resets) (F : ℕ → ℕ → ℝ) (S G : ℕ → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hG : ∀ k, G k ≤ γ*((lastDate q k:ℝ)+1))
    (hlong : ∀ᶠ k in atTop, ∀ t ∈ (blockWindow q k).times,
      q.δ*(t:ℝ) ≤ (t:ℝ)+1-q.s k →
      budget (blockWindow q) F S G k + (F k t - S t) ≤ -(t:ℝ)^(1/3:ℝ))
    (hshort : ∀ᶠ k in atTop, ∀ t ∈ (blockWindow q k).times,
      (t:ℝ)+1-q.s k < q.δ*(t:ℝ) →
      γ*q.s k + (F k t - S t) ≤ -2*(t:ℝ)^(1/3:ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, budget (blockWindow q) F S G k ≤ γ*q.s k + C := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hlong.and hshort)
  let C := max 0 (budget (blockWindow q) F S G a - γ*q.s a)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C,hC,eventually_atTop.mpr ⟨a,?_⟩⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h : budget (blockWindow q) F S G a - γ*q.s a ≤ C := le_max_right _ _
    linarith
  | succ k hk ih =>
    obtain ⟨t,ht,he⟩ := peak_witness (blockWindow q k) (fun t => net (F k t) (S t) (G k))
    have ht₁ : 1 ≤ (t:ℝ) := by
      exact_mod_cast (block_bounds q k).1.trans_le (mem_Icc.mp ht).1
    have hm : 1 ≤ (t:ℝ)^(1/3:ℝ) := Real.one_le_rpow ht₁ (by norm_num)
    have hx : budget (blockWindow q) F S G k + (F k t - S t) ≤ C-1 := by
      rcases le_or_gt (q.δ*(t:ℝ)) ((t:ℝ)+1-q.s k) with hl|hs
      · linarith only [(ha k hk).1 t ht hl, hC, hm]
      · linarith only [(ha k hk).2 t ht hs, ih, hm]
    have hg : G k ≤ γ * q.s (k+1) := by
      have h := hG k
      rwa [lastDate, Nat.cast_sub (block_bounds q (k+1)).1, Nat.cast_one,
        sub_add_cancel] at h
    have hmono := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (q.mono.monotone (Nat.le_succ k))) hγ
    have hnet : net (F k t) (S t) (G k) ≤ F k t - S t + G k := by
      rw [net_eq_min]
      exact min_le_right _ _
    have hceil := Int.ceil_lt_add_one (net (F k t) (S t) (G k))
    rw [budget, sum_range_succ]
    change budget (blockWindow q) F S G k + roundedGain (blockWindow q k) (F k) S (G k) ≤ _
    rw [roundedGain, Int.cast_max, Int.cast_zero, he, add_max]
    exact max_le (by linarith only [hx,hg,hnet,hceil]) (by linarith only [ih,hmono])

/-- After the budget bound is obtained with its fixed constant, move
    the cutoff forward until the cube-root margin absorbs that constant. -/
theorem cap_transient (q : Resets) (F : ℕ → ℕ → ℝ) (S G : ℕ → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hG : ∀ k, G k ≤ γ*((lastDate q k:ℝ)+1))
    (hlong : ∀ᶠ k in atTop, ∀ t ∈ (blockWindow q k).times,
      q.δ*(t:ℝ) ≤ (t:ℝ)+1-q.s k →
      budget (blockWindow q) F S G k + (F k t - S t) ≤ -(t:ℝ)^(1/3:ℝ))
    (hshort : ∀ᶠ k in atTop, ∀ t ∈ (blockWindow q k).times,
      (t:ℝ)+1-q.s k < q.δ*(t:ℝ) →
      γ*q.s k + (F k t - S t) ≤ -2*(t:ℝ)^(1/3:ℝ)) :
    ∀ᶠ k in atTop, ∀ t ∈ (blockWindow q k).times,
      budget (blockWindow q) F S G k + (F k t - S t) ≤ -(t:ℝ)^(1/3:ℝ) := by
  obtain ⟨C,_,hbudget⟩ := cap_budget_excess q F S G hγ hG hlong hshort
  have hlim : Tendsto (fun t : ℕ => (t:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop C))
  filter_upwards [hlong,hshort,hbudget,eventually_ge_atTop m] with k hl hs hb hk t ht
  rcases le_or_gt (q.δ*(t:ℝ)) ((t:ℝ)+1-q.s k) with hp|hp
  · exact hl t ht hp
  · have hC := hm t (hk.trans ((q.mono.id_le k).trans (mem_Icc.mp ht).1))
    linarith only [hb,hs t ht hp,hC]

end Irregular
