import WalkAssumptions
import ExpectedGenerator
import OUPotential
open Real MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Lacunary

def slopeBound (U : ℝ) := 14*(1+2*U)^2*exp ((2*U)^2/2)
def driftBound (U : ℝ) (l : ℕ) := 24*U^3*slopeBound U*(1 / √(l:ℝ))
def momentBound (R v W : ℝ) := 12 + 6*v*exp (v^2/2) + W*tailCost R v

namespace StandardWalk
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : ℕ → Ω → ℝ} {R : ℝ} (W : StandardWalk P Z R)
include W

theorem drift (b : ℕ → ℝ) {l j : ℕ} (hl : 0 < l) (hj : l ≤ j)
    {U : ℝ} (hu : 1 ≤ U) (hr : R ≤ U) (hc : b j ≤ U) :
    |(∫ ω in surviving Z b l j, ouPotential (walkState Z (j+1) ω) ∂P) -
      potentialAt P Z b l ouPotential j - tick j * massAt P Z b l j| ≤
      driftBound U l * tick j := by
  have hd : 0 ≤ slopeBound U := by unfold slopeBound; positivity
  have ht := expected_generator_error P (F := ouPotential)
    (surviving Z b l j) (walkState Z j) (Z j)
    (surviving_measurable Z W.meas b l j) (walkState_measurable Z W.meas j) (W.meas j)
    (surviving_indep P Z W.meas W.indep b l j) hu hd (jump_unit j).1.le (jump_unit j).2
    (walkState_bound P Z W.bound j) ((W.bound j).mono fun _ h => h.trans hr)
    ((W.scaled_state j).mono fun _ h => h.trans hr)
    (Filter.Eventually.of_forall fun _ h => (h j (Finset.mem_Icc.mpr ⟨hj,le_rfl⟩)).trans hc)
    (walk_second_moment P Z W.meas W.indep W.bound W.centered W.second (hl.trans_le hj)).le
    (W.centered j) (W.second j)
    (continuous_iff_continuousAt.mpr fun x => (ouPotential_deriv x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x => (ouPotential_equation x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x => (ouPotential_third x).continuousAt)
    (fun t => (ouPotential_equation t).deriv)
    (fun t ht => ⟨(ouPotential_deriv t).differentiableAt,
      (ouPotential_equation t).differentiableAt,(ouPotential_third t).differentiableAt,
      ouPotential_derivatives (by linarith) ht⟩)
  simp_rw [walkState_update Z j]
  nth_rw 2 [jump_square] at ht
  refine ht.trans ?_
  have hu' : 0 ≤ U := by linarith
  have he' := mul_le_mul_of_nonneg_left (jump_le hl hj)
    (show 0 ≤ 24*U^3*slopeBound U*(jump j)^2 by positivity)
  unfold driftBound
  rw [← jump_square]
  linarith only [he']

theorem moment (b : ℕ → ℝ) {l j : ℕ} (hl : 0 < l) (hj : l ≤ j)
    {v G : ℝ} (hv : 0 ≤ v) (hc : v ≤ b j) (hg : ouPotential (b j) ≤ G) :
    |potentialAt P Z b l ouPotential j| ≤ momentBound R v G := by
  have h := ouPotential_moment P (walkState Z j) (surviving Z b l j)
    (walkState_measurable Z W.meas j) (walkState_bound P Z W.bound j)
    (walk_second_moment P Z W.meas W.indep W.bound W.centered W.second (hl.trans_le hj))
    hv hc (surviving_measurable Z W.meas b l j)
    (Filter.Eventually.of_forall fun _ h => h j (Finset.mem_Icc.mpr ⟨hj,le_rfl⟩))
    (bounded_walk_tail P Z W.pos W.meas W.indep W.bound W.centered (hl.trans_le hj) hv)
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hg (exp_pos _).le))

end StandardWalk
end Lacunary
