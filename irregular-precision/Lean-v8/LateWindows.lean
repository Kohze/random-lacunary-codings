import ResetSchedule

open Filter Real Finset
noncomputable section
namespace Irregular

/-- Below each fixed epoch both the epoch and block number lie in a finite box. -/
theorem eligible_epoch_tendsto (q : Resets) :
    Tendsto (fun u : Eligible q => u.val.1) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro m
  rw [eventually_cofinite]
  have hfin : (Set.Iio m ×ˢ Set.Iio ((2:ℕ)^m)).Finite :=
    (Set.finite_Iio m).prod (Set.finite_Iio _)
  apply (hfin.preimage (Set.injOn_of_injective (f := fun u : Eligible q => u.val)
    Subtype.val_injective)).subset
  intro u hu
  have hlt : u.val.1 < m := lt_of_not_ge hu
  have ht := firstTest_spec q u
  exact ⟨hlt, ((q.mono.id_le _).trans ht.1.1).trans_lt
    (ht.2.2.1.trans_le (Nat.pow_le_pow_right (by decide) hlt))⟩

theorem eligible_times_late (q : Resets) (m : ℕ) :
    ∀ᶠ u : Eligible q in cofinite, ∀ t ∈ eligibleTimes q u.val, m ≤ t := by
  filter_upwards [(eligible_epoch_tendsto q).eventually (eventually_ge_atTop m)] with u hu t ht
  exact hu.trans ((show u.val.1 < 2^u.val.1 from Nat.lt_two_pow_self).le.trans (mem_filter.mp ht).2.1)

/-- Any fixed cost per completed long block, including one charge for the
    terminal block, is uniformly sublinear at all dates in eligible windows. -/
theorem long_blocks_sublinear (q : Resets) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ u : Eligible q in cofinite, ∀ t ∈ eligibleTimes q u.val,
      C * (((longBlocks q u.val.2).card:ℝ)+1) ≤ ε * (t:ℝ) := by
  let K := 2/(1-√(1-q.δ)) * √2 + 1
  have hr : √(1-q.δ) < 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [q.pos])
  have hlim : Tendsto (fun l : ℕ => (C*K) * (((l:ℝ)+1) / 2^l)) atTop (nhds 0) := by
    have ht := fun k : ℕ => tendsto_pow_const_div_const_pow_of_one_lt k
      (show (1:ℝ) < 2 by norm_num)
    simpa only [pow_one, pow_zero, add_div, zero_add, mul_zero] using
      ((ht 1).add (ht 0)).const_mul (C*K)
  filter_upwards [(eligible_epoch_tendsto q).eventually
    (hlim.eventually (gt_mem_nhds hε))] with u hu t ht
  have hcard : ((longBlocks q u.val.2).card:ℝ)+1 ≤ K * ((u.val.1:ℝ)+1) := by
    refine (reset_profile q u).card_bound (Real.sqrt_nonneg _) hr ?_
    intro k _
    exact_mod_cast (block_bounds q k).1.trans_le (block_bounds q k).2
  have hlow : (2:ℝ)^u.val.1 ≤ (t:ℝ) := by exact_mod_cast (mem_filter.mp ht).2.1
  change C*K * (((u.val.1:ℝ)+1) / 2^u.val.1) < ε at hu
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_assoc] at hu
  exact (mul_le_mul_of_nonneg_left hcard hC).trans
    (hu.le.trans (mul_le_mul_of_nonneg_left hlow hε.le))

end Irregular
