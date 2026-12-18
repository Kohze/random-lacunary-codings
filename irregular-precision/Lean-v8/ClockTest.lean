import Clocks
import Increment

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_peak (W : Window) (f : Ω → ℕ → ℝ)
    (h : ∀ t, Measurable fun ω => f ω t) :
    Measurable fun ω => peak W (f ω) := by
  apply measurable_of_Ioi
  intro b
  have eq : (fun ω => peak W (f ω)) ⁻¹' Set.Ioi b =
      ⋃ t ∈ W.times, {ω | b < f ω t} := by
    ext ω
    change (b < peak W (f ω)) ↔ _
    rw [Set.mem_iUnion₂]
    constructor
    · intro hp
      obtain ⟨i,hi,he⟩ := peak_witness W (f ω)
      exact ⟨i,hi,hp.trans_eq he⟩
    · rintro ⟨i,hi,hb⟩
      exact lt_of_lt_of_le hb (le_peak W _ hi)
  rw [eq]
  exact W.times.measurableSet_biUnion (fun i _ => measurableSet_lt measurable_const (h i))

theorem measurable_clock_value (P : Calendar) (N : ℕ → ℕ) (I a : ℝ)
    (B S : Ω → ℕ → ℝ) (hb : ∀ t, Measurable fun ω => B ω t)
    (hs : ∀ t, Measurable fun ω => S ω t) :
    Measurable fun ω => value P.test (clockTrace P N I a (B ω) (S ω)) := by
  have hu (t : ℕ) : Measurable fun ω => observed N I a (B ω) t :=
    measurable_const.add (measurable_const.mul (hb (N t)))
  unfold value score
  apply Measurable.add
  · apply Finset.measurable_fun_sum
    intro k _
    unfold profit
    apply Measurable.max _ measurable_const
    apply measurable_peak
    intro t
    exact ((hu t).sub (hu (P.prev k))).sub (((hs t).sub measurable_const).max measurable_const)
  · apply measurable_peak
    intro t
    exact ((hu t).sub (hu P.start)).sub (hs t)

/-- The mixed Gaussian crossing series for one observation clock. -/
def clockProb (μ : Measure Ω) (P : Calendar) (N : ℕ → ℕ) (I a σ : ℝ)
    (B S : Ω → ℕ → ℝ) :=
  scoreProb μ P.test (fun ω => clockTrace P N I a (B ω) (S ω)) σ

/-- Compare the actual count-indexed Gaussian series. hcost and hsum are
    deterministic inequalities on the calendar, increment variance bounds
    and two count sequences. Only one-dimensional Gaussian laws are used. -/
theorem clock_series_comparison (μ : ℕ → Measure Ω) [∀ l, IsProbabilityMeasure (μ l)]
    (P : ℕ → Calendar) (N M : ℕ → ℕ) {I a : ℝ} (hi : 0 ≤ I) (ha : 0 ≤ a)
    (B S : ℕ → Ω → ℕ → ℝ) (σ b V : ℕ → ℝ) (v : ℕ → ℕ → NNReal)
    (hd : ∀ l, separated (P l).test)
    (hσ : ∀ l, 0 < σ l) (hb : ∀ l, 0 < b l) (hV : ∀ l, 0 < V l)
    (hB : ∀ l t, Measurable fun ω => B l ω t)
    (hS : ∀ l t, Measurable fun ω => S l ω t)
    (hv : ∀ l, ∀ t ∈ dates (P l), (v l t : ℝ) ≤ V l)
    (hlaw : ∀ l, ∀ t ∈ dates (P l),
        HasLaw (fun ω => B l ω (N t) - B l ω (M t))
          (gaussianReal 0 (v l t)) (μ l))
    (hsum : Summable fun l => ((dates (P l)).card : ℝ) * 2 *
       exp (-((b l)^2)/(2*V l)))
    {C : ℝ} (hC : 0 ≤ C)
    (hcost : ∀ᶠ l in atTop,
        charge (P l) (deviation N M I a (b l)) ≤ C / √(log (l:ℝ)) * σ l) :
    (Summable fun l => clockProb (μ l) (P l) N I a (σ l) (B l) (S l)) ↔
     Summable fun l => clockProb (μ l) (P l) M I a (σ l) (B l) (S l) := by
  let E := fun l => badDates (P l) N M (B l) (b l)
  have he : Summable fun l => (μ l).real (E l) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ hsum
    intro l
    exact gaussian_max_increment (μ l) (dates (P l))
      (fun t ω => B l ω (N t) - B l ω (M t)) (v l) (hb l) (hV l) (hv l) (hlaw l)
  apply score_series_stability μ (fun l => (P l).test)
    (fun l ω => clockTrace (P l) N I a (B l ω) (S l ω))
    (fun l ω => clockTrace (P l) M I a (B l ω) (S l ω)) σ hσ hd
    (fun l => measurable_clock_value _ _ _ _ _ _ (hB l) (hS l))
    (fun l => measurable_clock_value _ _ _ _ _ _ (hB l) (hS l))
    (fun l => measurable_badDates _ _ _ _ _ (hB l)) he hC
  filter_upwards [hcost] with l h
  intro ω hw
  exact clock_near _ _ _ hi ha _ _ (fun t ht => le_of_not_gt fun h' =>
    hw ⟨t,ht,h'⟩) h

end Irregular
