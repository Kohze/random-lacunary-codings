import HazardQuadrature
open MeasureTheory Real Set
open Lacunary

example {a b μ : ℝ} (n : ℕ) (ha : 0 < a) (hab : a ≤ b) (hμ : 0 < μ) :
    |(∑ i ∈ Finset.range n, μ / log 2 * (1 / (a+i*μ))) -
      (log b - log a) / log 2| ≤
      ((n:ℝ)*(1/a^2*μ^2) + 1/a*|a+n*μ-b|) / log 2 := by
  have h := hazard_quadrature_of_deriv (w := fun _ => 1) (w' := fun _ => 0) continuous_const
    n ha hab hμ (D := 0) (M := 1) le_rfl zero_le_one
    (fun _ _ => le_of_eq abs_one)
    (fun _ _ => ⟨hasDerivAt_const _ _, le_of_eq abs_zero⟩)
  simpa only [zero_add, intervalIntegral.integral_const, smul_eq_mul, mul_one] using h

#print axioms Lacunary.hazard_quadrature
#print axioms Lacunary.hazard_quadrature_of_deriv
