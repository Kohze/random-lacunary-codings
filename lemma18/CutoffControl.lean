import CycleCutoffs
open Lacunary Real Set
noncomputable section

example : 8 < cycleCount 4 12 1 :=
  (cycle_count_iff (by norm_num : (4:ℝ) ≤ 12) (by norm_num : (0:ℝ) < 1) 8).mpr (by norm_num)

example : ¬ 9 < cycleCount 4 12 1 :=
  (cycle_count_iff (by norm_num : (4:ℝ) ≤ 12) (by norm_num : (0:ℝ) < 1) 9).not.mpr (by norm_num)

example : 0 < cycleCount 4 4 1 :=
  (cycle_count_iff (by norm_num : (4:ℝ) ≤ 4) (by norm_num : (0:ℝ) < 1) 0).mpr (by norm_num)

example (a b μ d : ℝ) (f : ℝ → ℝ) (κ η ζ : ℝ)
    (hwide : exp a + 1 ≤ exp b) (hμ : 0 < μ) (hd : μ ≤ d) (hspan : 4*d ≤ b-a)
    (hosc : ∀ x ∈ Icc a (b+4*d), ∀ y ∈ Icc a (b+4*d),
      |x-y| ≤ 3*d → |f x - f y| ≤ ζ) (ha : 0 < a) :
    let G := CycleWindow.truncated a b μ d f κ η ζ hwide hμ hd hspan hosc
    |(∑ i ∈ Finset.range G.n, μ / log 2 * (1 / (a+i*μ))) -
      (log b - log a) / log 2| ≤
      ((G.n:ℝ)*(1/a^2*μ^2) + 1/a*(5*d)) / log 2 := by
  let G := CycleWindow.truncated a b μ d f κ η ζ hwide hμ hd hspan hosc
  have h := G.cutoff_hazard (w := fun _ => 1) (w' := fun _ => 0) continuous_const
    ha hspan rfl rfl (D := 0) (M := 1) le_rfl zero_le_one
    (fun _ _ => le_of_eq abs_one)
    (fun _ _ => ⟨hasDerivAt_const _ _, le_of_eq abs_zero⟩) G.n (Or.inr rfl)
  simpa only [zero_add, intervalIntegral.integral_const, smul_eq_mul, mul_one, G,
    CycleWindow.truncated] using h

#print axioms Lacunary.cycle_count_iff
#print axioms Lacunary.cycle_cutoff_bounds
#print axioms Lacunary.CycleWindow.cutoff_hazard
