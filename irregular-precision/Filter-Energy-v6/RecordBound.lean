import RetentionRecursion
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

variable {C : ℝ} [Countable A] [MeasurableSingletonClass A]

theorem record_bound (b : Budget d ι C)
    (hi : Integrable d.opening (recordLaw p q)) (n : ℕ) (E : Set (Scales × Letters A)) :
    Integrable (d.H b n) (recordLaw p q) ∧
    (∫ w in E, d.H b n w ∂recordLaw p q) ≤ (recordLaw p q).real E +
      (∫ w, |d.opening w| ∂recordLaw p q) + ∑' j, d.futureCost b j := by
  let P := recordLaw p q
  have hm (k) : Measurable (d.H b (k+1)) :=
    ((d.raw_joint b.hc (b.i (d.s 0+k)) (d.s 0+k)).stronglyMeasurable.integral_prod_right').measurable
  have hj (k) : Integrable (d.Z b k) P := by
    cases k with
    | zero => exact hi
    | succ k => exact (d.budget_cost b _ (Nat.le_add_right _ k)).1
  have h₀ (k) (w) : 0 ≤ d.H b k w := ((d.retained_recursion b w).2 k).1
  have h₁ (k) (w) : d.H b (k+1) w ≤ d.H b k w + |d.Z b k w| :=
    (((d.retained_recursion b w).2 k).2).trans (add_le_add le_rfl (le_abs_self _))
  have h (k : ℕ) : Integrable (d.H b k) P ∧
      (∫ w in E, d.H b k w ∂P) ≤ P.real E + ∑ j ∈ range k, ∫ w, |d.Z b j w| ∂P := by
    induction k with
    | zero =>
      simp only [H,range_zero,sum_empty,add_zero,setIntegral_const,smul_eq_mul,mul_one]
      exact ⟨integrable_const _,le_rfl⟩
    | succ k ih =>
      have hu := ih.1.add (hj k).abs
      have hv : Integrable (d.H b (k+1)) P := by
        refine hu.mono' (hm k).aestronglyMeasurable ?_
        filter_upwards with w
        rw [Real.norm_eq_abs,abs_of_nonneg (h₀ _ _)]
        exact h₁ k w
      refine ⟨hv,(integral_mono hv.integrableOn hu.integrableOn (h₁ k)).trans ?_⟩
      rw [integral_add' ih.1.integrableOn (hj k).abs.integrableOn,sum_range_succ,← add_assoc]
      exact add_le_add ih.2 (setIntegral_le_integral (hj k).abs
        (ae_of_all _ fun _ => abs_nonneg _))
  refine ⟨(h n).1,(h n).2.trans ?_⟩
  rw [add_assoc]
  apply add_le_add le_rfl
  have hs := (d.budget_series b).1
  have hn (j) : 0 ≤ d.futureCost b j := integral_nonneg fun _ => abs_nonneg _
  cases n with
  | zero =>
    rw [range_zero,sum_empty]
    exact add_nonneg (integral_nonneg fun _ => abs_nonneg _) (tsum_nonneg hn)
  | succ n =>
    rw [sum_range_succ',add_comm]
    exact add_le_add le_rfl (hs.sum_le_tsum (range n) (fun j _ => hn j))

end FilterChain
end Irregular
