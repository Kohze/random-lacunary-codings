import MaskedAC
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Finset Real
noncomputable section
namespace Irregular

variable {A : Type*}

/-- Product of the one-letter tests, evaluated only at the selected dates. -/
def testLikelihood (S : Finset ℕ) (ℓ : ℕ → A → ℝ) (x : ℕ → A) : ℝ :=
  ∏ j ∈ S, ℓ j (x j)

/-- Positivity is only required at the letters actually seen by this test. -/
theorem log_test (S : Finset ℕ) (ℓ : ℕ → A → ℝ) (x : ℕ → A)
    (hp : ∀ j ∈ S, 0 < ℓ j (x j)) {b : ℝ}
    (hb : b ≤ ∑ j ∈ S, Real.log (ℓ j (x j))) : Real.exp b ≤ testLikelihood S ℓ x := by
  apply (Real.exp_le_exp.mpr hb).trans_eq
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun j hj => Real.exp_log (hp j hj)

variable [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

/-- A test supported on dates at or after m is measurable from the m-suffix. -/
theorem test_suffix (m : ℕ) (S : Finset ℕ) (ℓ : ℕ → A → ℝ) (hs : ∀ j ∈ S, m ≤ j) :
    Measurable[MeasurableSpace.comap (dropLetters m) MeasurableSpace.pi]
      (testLikelihood S ℓ) := by
  have hd : Measurable[MeasurableSpace.comap (dropLetters m) MeasurableSpace.pi]
      (dropLetters (A := A) m) := measurable_iff_comap_le.mpr le_rfl
  refine Finset.measurable_fun_prod S (f := fun j (x : ℕ → A) => ℓ j (x j)) ?_
  intro j hj
  have h := (measurable_of_countable (ℓ j)).comp ((measurable_pi_apply (j-m)).comp hd)
  simpa only [Function.comp_def, dropLetters, Nat.add_sub_of_le (hs j hj)] using h

/-- The product test has mean at most one under the reference product law.
The integrability assumption avoids the undefined-integral convention. -/
theorem test_likelihood (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (S : Finset ℕ) (ℓ : ℕ → A → ℝ) (hn : ∀ j ∈ S, ∀ a, 0 ≤ ℓ j a)
    (hi : ∀ j ∈ S, Integrable (ℓ j) (p j))
    (hm : ∀ j ∈ S, (∫ a, ℓ j a ∂p j) ≤ 1) :
    (∀ x, 0 ≤ testLikelihood S ℓ x) ∧ Integrable (testLikelihood S ℓ) (Measure.infinitePi p) ∧
      (∫ x, testLikelihood S ℓ x ∂Measure.infinitePi p) ≤ 1 := by
  refine ⟨fun x => Finset.prod_nonneg fun j hj => hn j hj (x j), ?_⟩
  let X (j : ℕ) (x : ℕ → A) := ℓ j (x j)
  have hX : ∀ j, Measurable (X j) :=
    fun j => (measurable_of_countable (ℓ j)).comp (measurable_pi_apply j)
  have hind : iIndepFun X (Measure.infinitePi p) :=
    iIndepFun_infinitePi (P := p) (X := ℓ) fun j => measurable_of_countable (ℓ j)
  have hl (j : ℕ) : HasLaw (fun x : ℕ → A => x j) (p j) (Measure.infinitePi p) :=
    ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval p j⟩
  have hprod : Integrable (∏ j ∈ S, X j) (Measure.infinitePi p) ∧
      (∫ x, (∏ j ∈ S, X j) x ∂Measure.infinitePi p) = ∏ j ∈ S, ∫ a, ℓ j a ∂p j := by
    clear hn hm
    induction S using Finset.cons_induction with
    | empty =>
      simp
      exact integrable_const (1:ℝ)
    | cons j T hj ih =>
      obtain ⟨hT, he⟩ := ih (fun i h => hi i (mem_cons.mpr (.inr h)))
      have hj' := hi j (mem_cons.mpr (.inl rfl))
      have hij := (hind.indepFun_finsetProd_of_notMem hX hj).symm
      have hx : Integrable (X j) (Measure.infinitePi p) := (hl j).integrable_comp hj'
      rw [prod_cons, prod_cons]
      refine ⟨hij.integrable_mul hx hT, ?_⟩
      rw [hij.integral_mul_eq_mul_integral hx.1 hT.1, he]
      exact congrArg (fun r => r * _) ((hl j).integral_comp hj'.1)
  have eq : testLikelihood S ℓ = ∏ j ∈ S, X j := by
    ext x
    rw [Finset.prod_apply]
    rfl
  rw [eq, hprod.2]
  exact ⟨hprod.1, Finset.prod_le_one₀ (fun j hj => integral_nonneg (hn j hj)) hm⟩

end Irregular
