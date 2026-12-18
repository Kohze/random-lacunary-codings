import WindowSchedule

open Real Filter Finset
noncomputable section
namespace Irregular

/-- Traces sampled from a cumulative information path and a shared scale path. -/
def cumulativeTrace (P : Calendar) (F S : ℕ → ℝ) : Trace :=
  { F := fun k t => F t - F (P.prev k)
    f := fun t => F t - F P.start
    S := S }

def scheduleError (p : WindowSchedule) (C : ℝ) (i : ℕ) :=
  C * (2:ℝ)^((p.epoch i:ℝ)*(11/25))

/-- The exponent gap 9/20 - 11/25 = 1/100 absorbs any linear factor
    in the dyadic epoch, including the count of completed blocks. -/
theorem schedule_error_budget (p : WindowSchedule) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ i in atTop,
      (((p.P i).test.K.card : ℝ)+1) * (2 * scheduleError p C i) ≤ buffer p i := by
  let K := 2/(1-p.r) * √2 + 1
  let q := (2:ℝ)^((1:ℝ)/100)
  have hK : 0 ≤ K := by
    have hr := sub_pos.mpr p.hr'
    unfold K
    positivity
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ht : Tendsto (fun l : ℕ => (4*K*C) * ((l:ℝ) / q^l)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hq).const_mul (4*K*C)
  have he := tendsto_epoch_atTop p.geom.bound
  filter_upwards [he.eventually (ht.eventually (gt_mem_nhds zero_lt_one)),
    he.eventually (eventually_ge_atTop 1)] with i hi h1
  have hcard := (p.profile i).card_bound p.hr p.hr'
    (fun k hk => by exact_mod_cast (p.previous i k hk).1)
  have h1' : (1:ℝ) ≤ p.epoch i := by exact_mod_cast h1
  have hq0 : 0 < q := by linarith
  have hcost : K * ((p.epoch i : ℝ)+1) * (2*C) ≤ q^(p.epoch i) := by
    change (4*K*C) * ((p.epoch i:ℝ) / q^(p.epoch i)) < (1:ℝ) at hi
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hi
    linarith only [hi, mul_le_mul_of_nonneg_left h1' (show 0 ≤ 2*K*C by positivity)]
  have h0 : 0 ≤ scheduleError p C i := by unfold scheduleError; positivity
  apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * scheduleError p C i)).trans
  change K * ((p.epoch i:ℝ)+1) * (2 * scheduleError p C i) ≤ _
  unfold scheduleError buffer
  rw [← mul_assoc 2 C, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hcost (by positivity)).trans_eq ?_
  unfold q
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  ring

theorem schedule_near (p : WindowSchedule) (X Y : ℕ → Trace) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ i in atTop,
      (∀ k ∈ (p.P i).test.K, ∀ t ∈ ((p.P i).test.W k).times,
        |(X i).F k t - (Y i).F k t| ≤ scheduleError p C i ∧
        |(X i).S t - (Y i).S t| ≤ scheduleError p C i) ∧
      (∀ t ∈ (p.P i).test.J.times,
        |(X i).f t - (Y i).f t| ≤ scheduleError p C i ∧
        |(X i).S t - (Y i).S t| ≤ scheduleError p C i)) :
    ∀ᶠ i in atTop, Near (p.P i).test (X i) (Y i) (buffer p i) := by
  filter_upwards [h, schedule_error_budget p hc] with i hi hb
  refine ⟨fun _ => 2 * scheduleError p C i, 2 * scheduleError p C i, ?_, ?_, ?_⟩
  · rw [sum_const, nsmul_eq_mul]
    rwa [add_mul, one_mul] at hb
  · intro k hk t ht
    obtain ⟨hF,hS⟩ := hi.1 k hk t ht
    rw [two_mul]
    exact add_le_add hF hS
  · intro t ht
    obtain ⟨hf,hS⟩ := hi.2 t ht
    rw [sub_sub_sub_comm, two_mul]
    exact (abs_sub _ _).trans (add_le_add hf hS)

/-- Cumulative errors are charged twice for an information increment
    (both endpoints), and once for the shared scale at the window date. -/
theorem cumulative_schedule_near (p : WindowSchedule) (F S F' S' : ℕ → ℝ)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ i in atTop, ∀ t : ℕ, t ≤ 2^(p.epoch i+1) →
      |F t - F' t| ≤ scheduleError p C i ∧ |S t - S' t| ≤ scheduleError p C i) :
    ∀ᶠ i in atTop, Near (p.P i).test (cumulativeTrace (p.P i) F S)
      (cumulativeTrace (p.P i) F' S') (buffer p i) := by
  apply schedule_near p (fun i => cumulativeTrace (p.P i) F S)
    (fun i => cumulativeTrace (p.P i) F' S') (C := 2*C) (by positivity)
  filter_upwards [h] with i hi
  have hdate (t : ℕ) (ht : t ∈ dates (p.P i)) :=
    hi t (Nat.le_of_lt_succ (mem_range.mp ((p.profile i).dates_subset ht)))
  have hdouble : scheduleError p (2*C) i = 2 * scheduleError p C i := mul_assoc _ _ _
  have hpair (t s : ℕ) (ht : t ∈ dates (p.P i)) (hs : s ∈ dates (p.P i)) :
      |(F t - F s) - (F' t - F' s)| ≤ scheduleError p (2*C) i ∧
      |S t - S' t| ≤ scheduleError p (2*C) i := by
    obtain ⟨hF,hS⟩ := hdate t ht
    rw [sub_sub_sub_comm, hdouble, two_mul]
    exact ⟨(abs_sub _ _).trans (add_le_add hF (hdate s hs).1),
      hS.trans (le_add_of_nonneg_right ((abs_nonneg _).trans hF))⟩
  constructor
  · intro k hk t ht
    exact hpair t ((p.P i).prev k)
      (mem_union_right _ (mem_biUnion.mpr ⟨k, hk, mem_insert_of_mem ht⟩))
      (mem_union_right _ (mem_biUnion.mpr ⟨k, hk, mem_insert_self _ _⟩))
  · intro t ht
    exact hpair t (p.P i).start (mem_union_left _ (mem_insert_of_mem ht))
      (mem_union_left _ (mem_insert_self _ _))

end Irregular
