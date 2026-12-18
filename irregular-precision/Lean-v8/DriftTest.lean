import LinearError
import WalkSmall
import LateWindows
import DriftBudget

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

theorem relative_score_error (q : Resets) (O : Set ℕ) (I v χ τ : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂canonicalWalk, ∀ᶠ u in cofinite,
      |randomScore q O I v χ τ x u - driftScore q O I χ u| ≤ ε * (firstTest q u : ℝ) := by
  let b := ε / (2*(3/q.δ+6))
  have hd := q.pos
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [walk_small (observationCount O) (observationCount_le O) (√v) τ hb] with x hx
  obtain ⟨A,hA,ha⟩ := affine_envelope _ hb.le (hx.mono fun _ h => h.1)
  obtain ⟨B,hB,hs⟩ := affine_envelope _ hb.le (hx.mono fun _ h => h.2)
  let C := A + B
  have hc : 0 ≤ C := add_nonneg hA hB
  filter_upwards [long_blocks_sublinear q (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hc)
    (half_pos he)] with u hu
  have ht : firstTest q u ∈ eligibleTimes q u.val := min'_mem _ _
  specialize hu _ ht
  apply (affine_pair_error q O I v χ τ x (C := C) hb.le
    (fun t => (ha t).trans (by unfold C; linarith))
    (fun t => (hs t).trans (by unfold C; linarith)) u).trans
  have hsum := longBlocks_date_sum q u ht
  have heq : 3*b*((firstTest q u:ℝ)/q.δ) + 6*b*(firstTest q u:ℝ) =
      ε/2 * (firstTest q u:ℝ) := by
    unfold b
    have h : 0 < 3/q.δ+6 := by positivity
    field_simp
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hsum hb.le,hu,heq]

/-- Two deterministic tests, uniform in the masks and report precision.
    A linear gap on the negative side is required eventually. A positive
    linear gap on any infinite subfamily suffices for divergence. -/
theorem drift_test (q : Resets) (O : Set ℕ) (I v χ : ℝ) {τ ε : ℝ}
    (hτ : 0 < τ) (he : 0 < ε) :
    ((∀ᶠ u in cofinite, driftScore q O I χ u ≤ -(ε * (firstTest q u : ℝ))) →
        Summable (maskedMass q O I v χ τ)) ∧
    ((∃ᶠ u in cofinite, ε * (firstTest q u : ℝ) ≤ driftScore q O I χ u) →
        ¬ Summable (maskedMass q O I v χ τ)) := by
  obtain ⟨x,hx,ha⟩ := ((relative_score_error q O I v χ τ he).and
    (masked_gaussian_alternative q O I v χ hτ)).exists
  have hp (u : Eligible q) : 0 ≤ 2 * resetBuffer q u := by unfold resetBuffer; positivity
  constructor
  · intro h
    by_contra hn
    obtain ⟨u,hu,hu',hu''⟩ := ((ha.2 hn).and_eventually (hx.and h)).exists
    rw [selection_iff] at hu
    change _ < randomScore q O I v χ τ x u at hu
    linarith only [hu,(abs_le.mp hu').2,hu'',hp u]
  · intro h hs
    obtain ⟨u,hu,hu',hu''⟩ := (h.and_eventually (hx.and (ha.1 hs))).exists
    rw [negative_iff] at hu''
    change randomScore q O I v χ τ x u < _ at hu''
    linarith only [hu,(abs_le.mp hu').1,hu'',hp u]

end Irregular
