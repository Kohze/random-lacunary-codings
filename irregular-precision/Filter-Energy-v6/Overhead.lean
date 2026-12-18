import FilterChain

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

/-- Two factors for summing class densities in squared norm and one for
    the block prices. Empty products also cover the initial profile. -/
theorem FilterChain.overhead (d : FilterChain p q κ) (S : ℕ → Finset ℤ) (i t : ℕ)
    {K : ℝ} (hK : 0 ≤ K) (hi : (i:ℝ) ≤ K * log (2+(t:ℝ)))
    (hs : ∀ j < i, ((S j).card:ℝ) ≤ exp (K*log (2+(t:ℝ))))
    (hp : ∀ j < i, d.price j ≤ exp (K*log (2+(t:ℝ)))) :
    ((∏ j ∈ range i, (S j).card : ℕ):ℝ)^2 * (∏ j ∈ range i, d.price j) ≤
      exp (3*K^2*(log (2+(t:ℝ)))^2) := by
  let L := log (2+(t:ℝ))
  have hL : 0 ≤ L := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) t])
  have hprod (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
      (hu : ∀ j < i, f j ≤ exp (K*L)) :
      (∏ j ∈ range i, f j) ≤ exp (K^2*L^2) := by
    calc
      _ ≤ ∏ _j ∈ range i, exp (K*L) :=
        prod_le_prod₀ (fun j _ => hf j) (fun j hj => hu j (mem_range.mp hj))
      _ = exp ((i:ℝ)*(K*L)) := by rw [prod_const,card_range,Real.exp_nat_mul]
      _ ≤ _ := exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hi (mul_nonneg hK hL)).trans_eq
        (by unfold L; ring))
  rw [Nat.cast_prod]
  have h₁ := hprod (fun j => ((S j).card:ℝ)) (fun _ => Nat.cast_nonneg _) hs
  have h₂ := hprod d.price d.price_nonneg hp
  refine (mul_le_mul (pow_le_pow_left₀ (prod_nonneg fun _ _ => Nat.cast_nonneg _) h₁ 2)
    h₂ (prod_nonneg fun j _ => d.price_nonneg j) (sq_nonneg _)).trans_eq ?_
  rw [sq (exp _),← exp_add,← exp_add]
  congr 1
  unfold L
  ring

end Irregular
