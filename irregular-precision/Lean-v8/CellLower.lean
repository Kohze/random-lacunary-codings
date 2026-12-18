import CellJoint
import CellRows
import CellMoment

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

theorem threshold_at_cell (z : ℝ) : z ≤ √((cellLevel z:ℝ)+1) := by
  have h : ⌊(max z 0)^2⌋ ≤ cellLevel z := le_max_right _ _
  have h' := Int.lt_floor_add_one ((max z 0)^2)
  refine (le_max_left z 0).trans (Real.le_sqrt_of_sq_le ?_)
  exact h'.le.trans (add_le_add (Int.cast_le.mpr h) le_rfl)

/-- A lower estimate for arbitrary thresholds, even when representatives are
    chosen from sparse clocks. Only one- and two-point Gaussian laws enter. -/
theorem cell_lower_bound {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (s : Finset ℕ) (U : ℕ → Ω → ℝ) (z x : ℕ → ℝ),
      (∀ i ∈ s, Measurable (U i)) →
      (∀ i ∈ s, HasLaw (U i) (gaussianReal 0 1) μ) →
      (∀ i ∈ s, ∀ j ∈ s, |x i - x j| ≤ L) →
      (∀ i ∈ s, ∀ j ∈ s, HasLaw
        (fun ω => (U i ω + U j ω) / √(2*(1+exp (-|x j - x i|/2)))) (gaussianReal 0 1) μ) →
      gaussianCells s z x ≤ C * μ.real {ω | ∃ i ∈ s, z i < U i ω} := by
  obtain ⟨R,hR,hr⟩ := cell_row_bound (cellDecay_pos L) hL
  refine ⟨(2*R/cellStep)^2 / (2*R),by have := cellStep_pos; positivity,?_⟩
  intro Ω mΩ μ hμ s U z x hm hl hd hj
  let D := occupiedCells s z x
  have hrep : ∀ c ∈ D, ∃ i ∈ s, oneCell (z i) (x i) = c := fun _ h => mem_image.mp h
  choose! r hmem he using hrep
  let E := fun c : ℤ × ℤ => {ω | √((c.1:ℝ)+1) < U (r c) ω}
  let A := {ω | ∃ i ∈ s, z i < U i ω}
  have hA : MeasurableSet A := by
    rw [show A = ⋃ i ∈ s, {ω | z i < U i ω} by ext; simp [A]]
    exact s.measurableSet_biUnion fun i hi => measurableSet_lt measurable_const (hm i hi)
  have h1 (c) (hc : c ∈ D) : cellLevel (z (r c)) = c.1 := congrArg Prod.fst (he c hc)
  have h2 (c) (hc : c ∈ D) : 1 ≤ c.1 := (le_max_left _ _).trans_eq (h1 c hc)
  have h3 (c) (hc : c ∈ D) : (1:ℝ) ≤ c.1 := by exact_mod_cast h2 c hc
  have h4 (c) (hc : c ∈ D) : c.2 = ⌊(c.1:ℝ)*x (r c)⌋ := by
    rw [← h1 c hc]
    exact (congrArg Prod.snd (he c hc)).symm
  have h5 := hr D (fun c => x (r c)) h2 h4 (fun _ hc _ hd' =>
    hd _ (hmem _ hc) _ (hmem _ hd'))
  refine weighted_cell_bound μ D E A hA
    (fun c hc => measurableSet_lt measurable_const (hm _ (hmem c hc))) ?_
    Prod.fst (fun c => normalTail √(c.1:ℝ)) cellStep_pos hR ?_ ?_
  · intro c hc ω hω
    refine ⟨r c,hmem c hc,lt_of_le_of_lt ?_ hω⟩
    rw [← h1 c hc]
    exact threshold_at_cell _
  · intro c hc
    exact cell_marginal_probability (hl _ (hmem c hc)) (zero_le_one.trans (h3 c hc))
  · intro c hc
    rw [mul_comm R]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h5 _ hc) (normalTail_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd' => ?_
    obtain ⟨hdm,hcd⟩ := mem_filter.mp hd'
    exact cell_joint_probability (hl _ (hmem c hc)) (hl _ (hmem d hdm))
      (hj _ (hmem c hc) _ (hmem d hdm)) (h3 c hc) (Int.cast_le.mpr hcd) (abs_nonneg _)
      (hd _ (hmem d hdm) _ (hmem c hc))

end Irregular
