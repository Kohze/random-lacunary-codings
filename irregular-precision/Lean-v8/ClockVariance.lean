import ClockSummable

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

/-- The Gaussian variance parameter includes coincident clock values. -/
def clockVariance (m n : ℕ) : NNReal := ⟨|(m:ℝ) - n|, abs_nonneg _⟩

@[simp] theorem clockVariance_real (m n : ℕ) :
    (clockVariance m n : ℝ) = |(m:ℝ) - n| := rfl

private theorem clockVariance_of_le {m n : ℕ} (h : n ≤ m) :
    clockVariance m n = ((m-n : ℕ) : NNReal) := by
  apply NNReal.eq
  rw [clockVariance_real, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [NNReal.coe_natCast, Nat.cast_sub h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : Ω → ℕ → ℝ}

/-- Only the marginal laws of forward Brownian increments are needed.
    Reflection covers dates where the second clock is ahead. -/
theorem clock_increment_law
    (h : ∀ i j : ℕ, i ≤ j → HasLaw (fun ω => B ω j - B ω i)
      (gaussianReal 0 ((j-i : ℕ) : NNReal)) μ) (m n : ℕ) :
    HasLaw (fun ω => B ω m - B ω n) (gaussianReal 0 (clockVariance m n)) μ := by
  rcases le_total n m with hn | hm
  · rw [clockVariance_of_le hn]
    exact h n m hn
  · have he : clockVariance m n = clockVariance n m := NNReal.eq (abs_sub_comm _ _)
    rw [he, clockVariance_of_le hm]
    simpa only [Pi.neg_def, neg_sub, neg_zero] using gaussianReal_neg (h m n hm)

theorem clock_increment_variance
    (h : ∀ i j : ℕ, i ≤ j → HasLaw (fun ω => B ω j - B ω i)
      (gaussianReal 0 ((j-i : ℕ) : NNReal)) μ) (m n : ℕ) :
    variance (fun ω => B ω m - B ω n) μ = |(m:ℝ) - n| := by
  have hμ := clock_increment_law h m n
  rw [← variance_id_map hμ.aemeasurable, hμ.map_eq, variance_id_gaussianReal]
  rfl

/-- The finite prefix is paid for by its maximum discrepancy. This gives a
    strictly positive envelope at every scale, even if the clocks agree. -/
theorem clock_variance_bound (P : ℕ → Calendar) (epoch : ℕ → ℕ) (N M : ℕ → ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hclock : ∀ᶠ t : ℕ in atTop, |(N t : ℝ) - M t| ≤ D * √(t:ℝ) / √(log (log (t:ℝ))))
    (hdates : ∀ l, dates (P l) ⊆ range (2^(epoch l+1)+1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ l, ∀ t ∈ dates (P l),
      (clockVariance (N t) (M t) : ℝ) ≤ K * √((2:ℝ)^(epoch l)) := by
  have hl : Tendsto (fun t : ℕ => log (log (t:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hclock.and (hl.eventually (eventually_ge_atTop 1)))
  obtain ⟨k,_,hk⟩ := exists_max_image (range (n+1))
    (fun t => |(N t : ℝ) - M t|) (by simp)
  let K := 1 + |(N k : ℝ) - M k| + D * √2
  have hp : 0 < K := by unfold K; positivity
  refine ⟨K, hp, ?_⟩
  intro l t ht
  rw [clockVariance_real]
  by_cases hnt : n ≤ t
  · obtain ⟨hd,hh⟩ := hn t hnt
    have hone : 1 ≤ √(log (log (t:ℝ))) := by
      simpa only [sqrt_one] using sqrt_le_sqrt hh
    have htl : t ≤ 2^(epoch l+1) := Nat.le_of_lt_succ (mem_range.mp (hdates l ht))
    have htr : (t:ℝ) ≤ (2:ℝ)^(epoch l+1) := by exact_mod_cast htl
    calc
      _ ≤ D * √(t:ℝ) := hd.trans (div_le_self (by positivity) hone)
      _ ≤ D * √((2:ℝ)^(epoch l+1)) := by gcongr
      _ = D * √2 * √((2:ℝ)^(epoch l)) := by rw [pow_succ', sqrt_mul (by norm_num), mul_assoc]
      _ ≤ K * √((2:ℝ)^(epoch l)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sqrt_nonneg _)
  · have hone : 1 ≤ √((2:ℝ)^(epoch l)) := by
      simpa only [sqrt_one] using sqrt_le_sqrt (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := epoch l))
    have hk' : |(N k : ℝ) - M k| ≤ K := by
      unfold K
      exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
    exact (hk t (mem_range.mpr (by omega))).trans
      (hk'.trans (le_mul_of_one_le_right hp.le hone))

end Irregular
