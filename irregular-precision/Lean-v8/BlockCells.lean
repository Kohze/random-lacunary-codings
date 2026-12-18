import BlockIndep
import ClockCells
import MaskedSeries

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

theorem block_clock (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (hN : Monotone N) (hτ : 0 < τ)
    (s : Finset ℕ) (ht : ∀ t ∈ s, 0 < t) :
    GaussianClock canonicalWalk s (blockMotion N b a τ) (blockVariance N b a τ) :=
  ⟨measurable_blockMotion N b a τ, fun t h => blockVariance_pos N b a τ hN hτ t (ht t h),
   fun _ _ _ _ hij => blockVariance_mono N b a τ hN hij,
   fun t _ => blockMotion_law N b a τ hN t,
   fun i _ j _ hij => blockMotion_increment_law N b a τ hN i j hij,
   fun _ _ _ _ hij => blockMotion_indep N b a τ hN hij⟩

theorem block_variance_bounds (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (hN : Monotone N)
    (hle : ∀ t, N t ≤ t) (t : ℕ) :
    τ^2 * t ≤ blockVariance N b a τ t ∧ blockVariance N b a τ t ≤ (a^2+τ^2)*t := by
  unfold blockVariance
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
      (Nat.cast_le.mpr (hN (min_le_right b t)))))
  rw [add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (hle t))) (sq_nonneg _)) _

/-- The scale walk starts at zero. Only the information walk
    is restarted. No independence between different tests is required. -/
def blockChance (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (s : Finset ℕ) (B : ℕ → ℝ) :=
  canonicalWalk.real {x | ∃ t ∈ s, B t < blockMotion N b a τ t x}

theorem block_cells_iff (N : ℕ → ℕ) (b : ℕ → ℕ) (a : ℝ) {τ K : ℝ}
    (hN : Monotone N) (hle : ∀ t, N t ≤ t) (hτ : 0 < τ) (hK : 1 ≤ K)
    (s : ℕ → Finset ℕ) (B : ℕ → ℕ → ℝ)
    (ht : ∀ᶠ i in atTop, ∀ t ∈ s i, 0 < t ∧ ∀ u ∈ s i, (t:ℝ) ≤ K*u) :
    (Summable fun i => blockChance N (b i) a τ (s i) (B i)) ↔
      Summable (fun i => gaussianCells (s i)
        (fun t => B i t / √(blockVariance N (b i) a τ t))
        (fun t => log (blockVariance N (b i) a τ t))) := by
  let V := fun i => blockVariance N (b i) a τ
  let X := fun i => blockMotion N (b i) a τ
  let z := fun i t => B i t / √(V i t)
  let D := (a^2 + τ^2)*K / τ^2
  have hD : 1 ≤ D := (one_le_div (by positivity : 0 < τ^2)).mpr
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (le_mul_of_one_le_right (by positivity) hK))
  have hpos : 0 < D := zero_lt_one.trans_le hD
  have hp : ∀ᶠ i in atTop, GaussianClock canonicalWalk (s i) (X i) (V i) := by
    filter_upwards [ht] with i hi
    exact block_clock N (b i) a τ hN hτ _ fun t hh => (hi t hh).1
  have hd : ∀ᶠ i in atTop, ∀ t ∈ s i, ∀ u ∈ s i, |log (V i t)-log (V i u)| ≤ log D := by
    filter_upwards [ht,hp] with i hi p
    have aux (t : ℕ) (ht' : t ∈ s i) (u : ℕ) (hu : u ∈ s i) :
        log (V i t)-log (V i u) ≤ log D := by
      rw [sub_le_iff_le_add, ← Real.log_mul hpos.ne' (p.pos u hu).ne']
      apply Real.log_le_log (p.pos t ht')
      calc
        _ ≤ (a^2+τ^2)*t := (block_variance_bounds N _ a τ hN hle t).2
        _ ≤ (a^2+τ^2)*(K*u) := mul_le_mul_of_nonneg_left ((hi t ht').2 u hu) (by positivity)
        _ = D * (τ^2*u) := by unfold D; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (block_variance_bounds N _ a τ hN hle u).1 hpos.le
    intro t hh u hu
    exact abs_sub_le_iff.mpr ⟨aux t hh u hu,aux u hu t hh⟩
  refine Iff.trans ?_ (clock_hit_series (fun _ => canonicalWalk) s X V z
    (Real.log_nonneg hD) hp hd)
  apply summable_congr_atTop
  filter_upwards [hp] with i p
  unfold blockChance clockHit
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun t => and_congr_right fun hh =>
    (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr (p.pos t hh))).symm

end Irregular
