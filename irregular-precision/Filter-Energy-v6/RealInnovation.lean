import SpreadUpdate
import ShiftedEnergy
open MeasureTheory Real
noncomputable section
namespace Irregular

theorem real_innovation (K f L : ℝ → ℝ) (z s x : ℝ) :
    ‖∫ u, logSignal (shiftedInput (fun y => (f y:ℂ)) K z)
      (fun v => ((L v - 1:ℝ):ℂ)) s x u‖^2 =
      (spreadChange K f (fun u => L (exp (s+u)*x)) z)^2 := by
  have e : logSignal (shiftedInput (fun y => (f y:ℂ)) K z)
      (fun v => ((L v - 1:ℝ):ℂ)) s x =
      fun u => (((K (z-u)*f u)*(L (exp (s+u)*x)-1):ℝ):ℂ) := by
    ext1 u
    simp only [logSignal, shiftedInput, Complex.ofReal_mul]
    ring
  rw [e, integral_complex_ofReal (f:=fun u => (K (z-u)*f u)*(L (exp (s+u)*x)-1)),  Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

end Irregular
