import Margins
import GaussShift

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

/-- Subtract a common independent component of the log scale from each
terminal value. Earlier blocks are disjoint from the terminal window. -/
def separated (T : Test) := ∀ k ∈ T.K, ∀ t ∈ (T.W k).times, t ∉ T.J.times

def injectFresh (T : Test) (x : Trace) (d : ℝ) : Trace :=
  {x with S := fun t => if t ∈ T.J.times then x.S t - d else x.S t}

theorem peak_translate (W : Window) (f g : ℕ → ℝ) (d : ℝ)
    (h : ∀ t ∈ W.times, g t = f t + d) :
    peak W g = peak W f + d := by
  obtain ⟨i,hi,he⟩ := peak_witness W f
  obtain ⟨j,hj,hg⟩ := peak_witness W g
  have h1 := le_peak W g hi
  have h2 := le_peak W f hj
  linarith [h i hi,h j hj]

/-- The shared perturbation leaves every retained profit unchanged. -/
theorem injectFresh_value (T : Test) (h : separated T) (x : Trace) (d : ℝ) :
    value T (injectFresh T x d) = value T x + d := by
  unfold value score
  rw [add_assoc]
  congr 1
  · apply sum_congr rfl
    intro k hk
    unfold profit
    congr 1
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    refine le_antisymm (peak_stable _ (e := 0) ?_) (abs_nonneg _)
    intro t ht
    simp only [injectFresh, ite_eq_right (h k hk t ht), sub_self, abs_zero, le_refl]
  · apply peak_translate
    intro t ht
    simp only [injectFresh, ite_eq_left ht]
    linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The comparison series, after isolating one standard normal coordinate
per entry. No independence across entries is needed. -/
def scoreProb (μ : Measure Ω) (T : Test) (X : Ω → Trace) (σ : ℝ) : ℝ :=
  (μ.prod (gaussianReal 0 1)).real
    {p : Ω × ℝ | 0 < value T (injectFresh T (X p.1) (σ * p.2))}

theorem scoreProb_eq (μ : Measure Ω) (T : Test) (X : Ω → Trace) {σ : ℝ}
    (hσ : 0 < σ) (h : separated T) :
    scoreProb μ T X σ = freshCrossing μ (fun x => -value T (X x) / σ) := by
  unfold scoreProb freshCrossing
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, injectFresh_value T h, div_lt_iff₀ hσ]
  rw [mul_comm]
  constructor <;> intro hp <;> linarith

/-- Theorem 11, transfer all the way from errors on the pre-maximum paths
to convergence of the mixed Gaussian series. E may depend on the histories. -/
theorem score_series_stability (μ : ℕ → Measure Ω) [∀ l, IsProbabilityMeasure (μ l)]
    (T : ℕ → Test) (X Y : ℕ → Ω → Trace) (σ : ℕ → ℝ)
    (hσ : ∀ l, 0 < σ l) (hd : ∀ l, separated (T l))
    (hx : ∀ l, Measurable fun x => value (T l) (X l x))
    (hy : ∀ l, Measurable fun x => value (T l) (Y l x))
    {E : ℕ → Set Ω} (hE : ∀ l, MeasurableSet (E l))
    (he : Summable fun l => (μ l).real (E l))
    {C : ℝ} (hC : 0 ≤ C)
    (hn : ∀ᶠ l in atTop, ∀ x ∉ E l, Near (T l) (X l x) (Y l x)
      ((C / √(log (l:ℝ))) * σ l)) :
    (Summable fun l => scoreProb (μ l) (T l) (X l) (σ l)) ↔
      Summable fun l => scoreProb (μ l) (T l) (Y l) (σ l) := by
  have hp (U : ℕ → Ω → Trace) :
      (fun l => scoreProb (μ l) (T l) (U l) (σ l)) =
      (fun l => freshCrossing (μ l) (fun x => -value (T l) (U l x) / σ l)) :=
    funext fun l => scoreProb_eq _ _ _ (hσ l) (hd l)
  rw [hp X, hp Y]
  apply summable_freshCrossing_iff μ hC
    (fun l => (hx l).neg.div_const _) (fun l => (hy l).neg.div_const _) hE he
  filter_upwards [hn] with l hl
  intro x h
  simp only [Pi.neg_apply]
  rw [← sub_div, neg_sub_neg, abs_div, abs_of_pos (hσ l), div_le_iff₀ (hσ l), abs_sub_comm]
  exact near_value (hl x h)

end Irregular
