import CanonicalWalk
import Increment

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

theorem canonical_walk_law (z t : ℕ) :
    HasLaw (fun x => streamWalk z x t) (gaussianReal 0 (t : NNReal)) canonicalWalk := by
  have he : Function.Injective (fun k : ℕ => 2*k+z) := by
    intro k l h
    dsimp at h
    omega
  have hg := iid_gaussian_sum (X := fun k => canonicalAxis (2*k+z))
    (fun _ => canonical_measurable _) (canonical_independent.precomp he)
    (fun _ => canonical_law _) (range t)
  rw [card_range] at hg
  have heq : (fun x => streamWalk z x t) = ∑ k ∈ range t, canonicalAxis (2*k+z) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rwa [heq]

/-- A clock that never runs ahead of calendar time admits a summable
linear-barrier bound. The clock may pause indefinitely. -/
theorem walk_linear_summable (z : ℕ) (N : ℕ → ℕ) (hN : ∀ t, N t ≤ t)
    {δ : ℝ} (hδ : 0 < δ) :
    Summable fun t : ℕ => canonicalWalk.real {x | δ * t < |streamWalk z x (N t)|} := by
  have hr : exp (-(δ^2)/2) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_
    ((summable_geometric_of_lt_one (exp_pos _).le hr).mul_left 2)
  intro t
  by_cases ht : t = 0
  · subst t
    simp only [pow_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; norm_num)
  have ht' : 0 < (t:ℝ) := by positivity
  have hv : ((N t : NNReal) : ℝ) ≤ (t:ℝ) := by rw [NNReal.coe_natCast]; exact_mod_cast hN t
  refine (gaussian_abs_increment canonicalWalk (mul_pos hδ ht') ht' hv
    (canonical_walk_law z (N t))).trans_eq ?_
  rw [← exp_nat_mul, show -((δ * (t:ℝ))^2) / (2*(t:ℝ)) =
    t * (-(δ^2)/2) by field_simp]

theorem walk_single_small (z : ℕ) (N : ℕ → ℕ) (hN : ∀ t, N t ≤ t)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂canonicalWalk, ∀ᶠ t : ℕ in atTop,
      |a * streamWalk z x (N t)| ≤ ε * (t:ℝ) := by
  let δ := ε / (1 + |a|)
  have hδ : 0 < δ := by unfold δ; positivity
  have hs := (walk_linear_summable z N hN hδ).tsum_ofReal_ne_top
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hs
  filter_upwards [ae_eventually_notMem hs] with x hx
  filter_upwards [hx] with t ht
  have hu : |streamWalk z x (N t)| ≤ δ * (t:ℝ) := le_of_not_gt ht
  rw [abs_mul]
  calc
    _ ≤ (1 + |a|) * (δ * (t:ℝ)) := by gcongr; linarith
    _ = ε * (t:ℝ) := by unfold δ; field_simp

theorem walk_small (N : ℕ → ℕ) (hN : ∀ t, N t ≤ t)
    (a τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂canonicalWalk, ∀ᶠ t : ℕ in atTop,
      |a * streamWalk 0 x (N t)| ≤ ε * (t:ℝ) ∧
      |τ * streamWalk 1 x t| ≤ ε * (t:ℝ) := by
  filter_upwards [walk_single_small 0 N hN a hε,
    walk_single_small 1 id (fun _ => le_rfl) τ hε] with x h₁ h₂
  exact h₁.and h₂

end Irregular
