import CellLower
import CellUpper
import BrownianPair

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

variable {Ω : Type} [MeasurableSpace Ω]

/-- Finite-dimensional hypotheses for a sampled Brownian path.
    Ties of the variance clock are permitted. -/
structure GaussianClock (μ : Measure Ω) (s : Finset ℕ) (X : ℕ → Ω → ℝ) (V : ℕ → ℝ) : Prop where
  meas : ∀ t, Measurable (X t)
  pos : ∀ t ∈ s, 0 < V t
  mono : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → V i ≤ V j
  law : ∀ t ∈ s, HasLaw (X t) (gaussianReal 0 (V t).toNNReal) μ
  inc : ∀ i ∈ s, ∀ j ∈ s, i ≤ j →
    HasLaw (fun ω => X j ω - X i ω) (gaussianReal 0 (V j-V i).toNNReal) μ
  indep : ∀ i ∈ s, ∀ j ∈ s, i ≤ j →
    IndepFun (fun ω (k : Fin (i+1)) => X k.val ω) (fun ω => X j ω - X i ω) μ

def clockHit (μ : Measure Ω) (s : Finset ℕ) (X : ℕ → Ω → ℝ) (V z : ℕ → ℝ) :=
  μ.real {ω | ∃ t ∈ s, z t < X t ω / √(V t)}

/-- The scalar crossing estimate in the proof of Theorem 10.
    Both constants are independent of the number of dates and the barriers. -/
theorem gaussian_clock_hit {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ℕ)
      (X : ℕ → Ω → ℝ) (V z : ℕ → ℝ), GaussianClock μ s X V →
      (∀ i ∈ s, ∀ j ∈ s, |log (V i) - log (V j)| ≤ L) →
      gaussianCells s z (fun t => log (V t)) ≤ C * clockHit μ s X V z ∧
      clockHit μ s X V z ≤ 2 * (exp 2+1) * gaussianCells s z (fun t => log (V t)) := by
  obtain ⟨C,hC,h⟩ := cell_lower_bound hL
  refine ⟨C,hC,?_⟩
  intro μ hμ s X V z p hd
  let U := fun t ω => X t ω / √(V t)
  have hl (i : ℕ) (hi : i ∈ s) : HasLaw (U i) (gaussianReal 0 1) μ :=
    brownian_normal (p.pos i hi) (p.law i hi)
  have hp (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hij : i ≤ j) :
      IndepFun (X i) (fun ω => X j ω - X i ω) μ := by
    exact (p.indep i hi j hj hij).comp (measurable_pi_apply (Fin.last i)) measurable_id
  exact ⟨h μ s U z (fun t => log (V t)) (fun i _ => (p.meas i).div_const _) hl hd
    (brownian_pair s X V p.pos p.law hp p.inc p.mono),
    cells_upper_probability μ s X z V p.pos p.meas hl p.indep
      (fun i hi j hj hij => gaussian_nonnegative_half μ (p.inc i hi j hj hij))⟩

theorem clock_hit_series (μ : ℕ → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (s : ℕ → Finset ℕ) (X : ℕ → ℕ → Ω → ℝ) (V z : ℕ → ℕ → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hp : ∀ᶠ i in atTop, GaussianClock (μ i) (s i) (X i) (V i))
    (hd : ∀ᶠ i in atTop, ∀ t ∈ s i, ∀ u ∈ s i, |log (V i t)-log (V i u)| ≤ L) :
    (Summable fun i => clockHit (μ i) (s i) (X i) (V i) (z i)) ↔
      Summable (fun i => gaussianCells (s i) (z i) (fun t => log (V i t))) := by
  obtain ⟨C,_,h⟩ := gaussian_clock_hit (Ω := Ω) hL
  constructor
  · intro hs
    refine Summable.of_norm_bounded_eventually (hs.mul_left C) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hp,hd] with i hi hj
    have hn : 0 ≤ gaussianCells (s i) (z i) (fun t => log (V i t)) :=
      Finset.sum_nonneg (fun _ _ => normalTail_nonneg _)
    rw [Real.norm_of_nonneg hn]
    exact (h _ _ _ _ _ hi hj).1
  · intro hs
    refine Summable.of_norm_bounded_eventually (hs.mul_left (2*(exp 2+1))) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hp,hd] with i hi hj
    rw [Real.norm_of_nonneg (show 0 ≤ clockHit (μ i) (s i) (X i) (V i) (z i) from measureReal_nonneg)]
    exact (h _ _ _ _ _ hi hj).2

end Irregular
