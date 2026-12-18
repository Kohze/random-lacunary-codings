import EqualTotals

open Filter Real
noncomputable section
namespace Irregular

private theorem history_scale_tendsto (q : Resets) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => (q.s i:ℝ)^r) atTop atTop := by
  have hs : Tendsto q.s atTop atTop :=
    tendsto_atTop_mono q.mono.id_le tendsto_id
  exact (tendsto_rpow_atTop hr).comp (tendsto_natCast_atTop_atTop.comp hs)

/-- The half-density envelope controls the entire history through a late
    reset, including the finite prefix before the envelope takes effect. -/
theorem history_counts (q : Resets) (O : Set ℕ) (ho : halfEnvelope O) :
    ∀ᶠ i in atTop, ∀ t : ℕ, t ≤ q.s i →
      |(observationCount O t:ℝ)-1/2*t| ≤ 129*(q.s i:ℝ)^(3/5:ℝ) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ho.and rough_rate_eventually)
  filter_upwards [(history_scale_tendsto q (by norm_num : (0:ℝ) < 3/5)).eventually
    (eventually_ge_atTop (n:ℝ))] with i hi t ht
  by_cases hnt : n ≤ t
  · obtain ⟨hc,_,hr⟩ := hn t hnt
    have hrate : roughRate t ≤ (t:ℝ)^(1/10:ℝ) := by
      apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg t),
        show (1/10:ℝ)*((5:ℕ):ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
      exact hr
    calc
      _ ≤ 129*√(t:ℝ)*roughRate t := hc
      _ ≤ 129*√(t:ℝ)*(t:ℝ)^(1/10:ℝ) := by gcongr
      _ = 129*(t:ℝ)^(3/5:ℝ) := by
        by_cases hz : t = 0
        · subst t
          norm_num [Real.zero_rpow]
        have hp : 0 < (t:ℝ) := by positivity
        rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hp]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast ht) (by norm_num)) (by norm_num)
  · have hu : (observationCount O t:ℝ) ≤ t := by exact_mod_cast observationCount_le O t
    have htn : (t:ℝ) ≤ n := by exact_mod_cast le_of_not_ge hnt
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (observationCount O t)]

/-- The two successive exponent gaps absorb all fixed coefficients. -/
theorem history_absorb (q : Resets) {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ i in atTop, 1100*τ*(q.s i:ℝ)^(3/5:ℝ) ≤ (q.s i:ℝ)^(2/3:ℝ) ∧
      (q.s i:ℝ)^(2/3:ℝ) ≤ τ*(q.s i:ℝ)/4 := by
  filter_upwards [(history_scale_tendsto q (by norm_num : (0:ℝ) < 1/15)).eventually
      (eventually_ge_atTop (1100*τ)),
    (history_scale_tendsto q (by norm_num : (0:ℝ) < 1/3)).eventually
      (eventually_ge_atTop (4/τ))] with i ha hb
  have hp : 0 < (q.s i:ℝ) := by exact_mod_cast (block_bounds q i).1
  constructor
  · refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (q.s i:ℝ)^(3/5:ℝ))).trans_eq ?_
    rw [← Real.rpow_add hp]
    norm_num
  · have hu := (div_le_iff₀ ht).mp hb
    have h := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (q.s i:ℝ)^(2/3:ℝ))
    rw [mul_right_comm, ← Real.rpow_add hp, show (1/3:ℝ)+2/3 = 1 by norm_num, Real.rpow_one] at h
    linarith

end Irregular
