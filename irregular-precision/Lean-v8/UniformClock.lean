import ClockCount
import ClockVariance
import EpochStability

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

theorem DyadicProfile.dates_subset {P : Calendar} {l : ℕ} {n : ℕ → ℝ} {r : ℝ}
    (hp : DyadicProfile P l n r) : dates P ⊆ range (2^(l+1)+1) := by
  intro t ht
  have h : (t:ℝ) ≤ 2 * (2:ℝ)^l := by
    rcases mem_union.mp ht with ht | ht
    · exact hp.terminal t ht
    obtain ⟨k,hk,htk⟩ := mem_biUnion.mp ht
    exact (hp.prior k hk t htk).trans (hp.upper k hk)
  rw [← pow_succ'] at h
  exact mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast h))

/-- Stability of the mixed Gaussian series on a bounded-multiplicity dyadic
    calendar, from a count discrepancy and one-sided Brownian increment laws.
    The enumeration need not be ordered and dyadic epochs can be empty. -/
theorem uniform_clock_stability {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ l, IsProbabilityMeasure (μ l)]
    (epoch : ℕ → ℕ) {L : ℕ}
    (hL : ∀ (S : Finset ℕ) (k : ℕ), (S.filter (fun j => epoch j = k)).card ≤ L)
    (P : ℕ → Calendar) (N M : ℕ → ℕ) {I a D r c : ℝ} (hi : 0 ≤ I) (ha : 0 ≤ a)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r < 1) (hc : 0 < c)
    (n : ℕ → ℕ → ℝ) (hg : ∀ l, DyadicProfile (P l) (epoch l) (n l) r)
    (hn : ∀ l, ∀ k ∈ (P l).test.K, 1 ≤ n l k)
    (B S : ℕ → Ω → ℕ → ℝ) (σ : ℕ → ℝ)
    (hd : ∀ l, separated (P l).test)
    (hσ : ∀ l, c * √((2:ℝ)^(epoch l)) ≤ σ l)
    (hB : ∀ l t, Measurable fun ω => B l ω t)
    (hS : ∀ l t, Measurable fun ω => S l ω t)
    (hlaw : ∀ l, ∀ i j : ℕ, i ≤ j → HasLaw (fun ω => B l ω j - B l ω i)
      (gaussianReal 0 ((j-i : ℕ) : NNReal)) (μ l))
    (hclock : ∀ᶠ t : ℕ in atTop,
      |(N t : ℝ) - M t| ≤ D * √(t:ℝ) / √(log (log (t:ℝ)))) :
    (Summable fun l => clockProb (μ l) (P l) N I a (σ l) (B l) (S l)) ↔
     Summable fun l => clockProb (μ l) (P l) M I a (σ l) (B l) (S l) := by
  have het := tendsto_epoch_atTop hL
  obtain ⟨K,hK,hv⟩ := clock_variance_bound P epoch N M hD hclock
    (fun l => (hg l).dates_subset)
  let V := fun k : ℕ => K * √((2:ℝ)^k)
  have hV (k) : 0 < V k := by unfold V; positivity
  have ht := clock_tolerance_cost (V := V) hK zero_lt_one (Eventually.of_forall fun _ => le_rfl)
  have hb := het.eventually ht
  simp only [div_mul_eq_mul_div] at hb
  have hK' : 0 ≤ 2/(1-r)*√2 + 1 := by
    have h := sub_pos.mpr hr'
    positivity
  obtain ⟨C,hC,hcost⟩ := dyadic_clock_charge P epoch het N M σ
    (fun l => clockTolerance V (epoch l)) hi ha hD zero_le_one hc hK' hclock
    (Eventually.of_forall hσ) hb (fun _ => (clockTolerance_pos hV _).le)
    (Eventually.of_forall fun l => (hg l).card_bound hr hr' (hn l)) hr hr' n
    (Eventually.of_forall hg)
  refine epoch_clock_series_comparison epoch hL μ P N M hi ha B S σ
    (fun l => clockTolerance V (epoch l)) (fun l => V (epoch l))
    (fun _ t => clockVariance (N t) (M t)) hd (fun l => lt_of_lt_of_le (by positivity) (hσ l))
    (fun _ => clockTolerance_pos hV _) (fun _ => hV _) hB hS hv
    (fun l t _ => clock_increment_law (hlaw l) _ _) ?_ hC hcost
  refine summable_of_epoch_bound hL (fun _ => by positivity)
    (clock_summable hV (show (0:ℝ) ≤ 3 by norm_num)) (fun _ => by positivity) ?_
  intro l
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (clock_card_le _ _ (hg l).dates_subset) (by norm_num)) (exp_pos _).le

end Irregular
