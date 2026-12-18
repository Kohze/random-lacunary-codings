import FreshScore
import Strip

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

/-- Conditional form of the margin step in Theorem 8. The Gaussian law
    is supplied one marginal at a time, without joint independence.
    The required joint assumption is the covariance bound cov. -/
theorem score_alternative {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℕ → Measure V)
    [∀ i, IsProbabilityMeasure (ν i)] (T : ℕ → Test)
    (X Y : ℕ → Ω → Trace) (U : ℕ → V → Trace) (m σ : ℕ → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hp : ∀ i, 0 < σ i)
    (hs : Summable fun i => m i / σ i)
    (hd : ∀ i, separated (T i))
    (hU : ∀ i, Measurable fun v => value (T i) (U i v))
    (law : ∀ (i : ℕ) (A : Set ℝ), MeasurableSet A →
        μ.real {ω | value (T i) (Y i ω) ∈ A} =
          ((ν i).prod (gaussianReal 0 1)).real
            {p : V × ℝ | value (T i) (injectFresh (T i) (U i p.1) (σ i * p.2)) ∈ A})
    (hc : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, Near (T i) (X i ω) (Y i ω) (m i))
    (he : ∀ i, MeasurableSet (hits T Y i))
    (epoch : ℕ → ℕ) {B : ℕ}
    (hB : ∀ (S : Finset ℕ) (k : ℕ), (S.filter (fun j => epoch j = k)).card ≤ B)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (cov : ∀ i j, let d := (epoch i - epoch j) + (epoch j - epoch i)
                  μ.real (hits T Y i ∩ hits T Y j) -
                    μ.real (hits T Y i) * μ.real (hits T Y j) ≤
                    (C * ((1 + (d:ℝ)) * r ^ d)) *
                    √(μ.real (hits T Y i) * μ.real (hits T Y j))) :
    ∀ᵐ ω ∂μ,
      ((Summable fun i => scoreProb (ν i) (T i) (U i) (σ i)) →
        ∀ᶠ i in atTop, Negative (T i) (X i ω) (2 * m i)) ∧
      ((¬ Summable fun i => scoreProb (ν i) (T i) (U i) (σ i)) →
        ∃ᶠ i in atTop, Selected (T i) (X i ω) (2 * m i)) := by
  have eqp : (fun i => scoreProb (ν i) (T i) (U i) (σ i)) =
      fun i => μ.real (hits T Y i) := by
    funext i
    exact (law i (Set.Ioi 0) measurableSet_Ioi).symm
  rw [eqp]
  have strip : Summable fun i => μ.real {ω | |value (T i) (Y i ω)| ≤ 4 * m i} := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ (hs.mul_left 8)
    intro i
    have hh := law i {z : ℝ | |z| ≤ 4 * m i}
      (measurableSet_le (show Measurable (fun x : ℝ => |x|) from continuous_abs.measurable) measurable_const)
    simp only [Set.mem_ofPred_eq, injectFresh_value _ (hd i)] at hh
    rw [hh]
    refine (fresh_strip_bound _ (hU i) (hp i) (mul_nonneg (by norm_num) (hm i))).trans ?_
    exact le_of_eq (by ring)
  have hfreq := frequent_iff_divergent_geometric μ (hits T Y) he epoch hB hC hr hr' cov
  have hclose : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop,
      |value (T i) (X i ω) - value (T i) (Y i ω)| ≤ m i :=
    hc.mono fun _ h => h.mono fun _ hi => near_value hi
  have hf := score_margin_transfer μ (fun i ω => value (T i) (Y i ω))
    (fun i ω => value (T i) (X i ω)) m strip hclose hfreq
  filter_upwards [hf] with ω hw
  constructor
  · intro h
    filter_upwards [hw.1 h] with i hi
    rw [negative_iff]
    simpa only [neg_mul] using hi
  · intro h
    exact (hw.2 h).mono fun i hi => (selection_iff _ _ _).mpr hi

end Irregular
