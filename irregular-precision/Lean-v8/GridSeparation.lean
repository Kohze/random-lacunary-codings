import MeshTree
import TrimBudget
import Separation

open Filter MeasureTheory Finset Real
noncomputable section
namespace Irregular

structure EpochGrid (κ : Type*) where
  choices : ℕ → Finset κ
  steps : ℕ → κ → List MeshStep
  P : ℝ
  C : ℝ
  A : ℝ
  hp : 0 ≤ P
  hc : 0 ≤ C
  count : ∀ n : ℕ, ((choices n).card:ℝ) ≤ exp (A*((n:ℝ)+1)^2)
  length : ∀ n, ∀ j ∈ choices n, ((steps n j).length:ℝ) ≤ A*((n:ℝ)+1)
  valid : ∀ n, ∀ j ∈ choices n, validMesh P ((2:ℝ)^n) C (steps n j)

abbrev Candidate (κ : Type*) := Σ _ : κ, List ℤ

variable {κ : Type*} (G : EpochGrid κ)

def candidates (n : ℕ) : Finset (Candidate κ) :=
  (G.choices n).sigma fun j => meshPaths (G.steps n j)

def testPenalty (n : ℕ) (j : Candidate κ) :=
  meshTax (G.steps n j.1) + ((2:ℝ)^n)^(9/20:ℝ)/2

/-- Every path uses the actual slab cost. The combinatorial overhead
    is summable after half of the retained margin pays for it. -/
theorem mesh_series :
    Summable fun n => ∑ j ∈ candidates G n, exp (-(testPenalty G n j)) := by
  obtain ⟨B,hb,h⟩ := mesh_paths_epoch G.hp G.hc G.A
  let a := fun n : ℕ => max G.A B*((n:ℝ)+1)^2
  refine likelihood_budget_of_counts G.choices (fun n j => meshPaths (G.steps n j))
    (fun n j => meshTax (G.steps n j)) a (fun n => ((2:ℝ)^n)^(9/20:ℝ)/2) ?_ ?_ ?_
  · exact fun n => (G.count n).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  · intro n j hj
    exact (h n _ (G.valid n j hj) (G.length n j hj)).trans (Real.exp_le_exp.mpr
      (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) _))
  simpa only [a,mul_assoc] using trim_summable (2*max G.A B)

variable {Ω Y : Type*} [MeasurableSpace Ω] [mY : MeasurableSpace Y]

/-- A finite test can be applied to any observable suffix once candidate
    coverage has been established on the true distribution. -/
theorem grid_separation (P Q : Measure Ω) [IsFiniteMeasure P] (f : Ω → Y) (hf : Measurable f)
    (L : ℕ → Candidate κ → Ω → ℝ)
    (hm : ∀ᶠ n in atTop, ∀ j ∈ candidates G n, Measurable[MeasurableSpace.comap f mY] (L n j))
    (hn : ∀ n, ∀ j ∈ candidates G n, 0 ≤ᵐ[P] L n j)
    (hi : ∀ n, ∀ j ∈ candidates G n, Integrable (L n j) P)
    (he : ∀ n, ∀ j ∈ candidates G n, (∫ x, L n j x ∂P) ≤ 1)
    (hq : ∀ᵐ x ∂Q, ∃ᶠ n in atTop, ∃ j ∈ candidates G n, exp (testPenalty G n j) ≤ L n j x) :
    P.map f ⟂ₘ Q.map f := by
  refine likelihood_suffix_singular P Q f hf (candidates G) L (testPenalty G) ?_
    hn hi he (mesh_series G) hq
  filter_upwards [hm] with n h
  let _ : MeasurableSpace Ω := MeasurableSpace.comap f mY
  exact (candidates G n).measurableSet_biUnion fun j hj =>
    measurableSet_le measurable_const (h j hj)

end Irregular
