import ResidualEnergy
import ResponseFatou
import LogInput
import Dilation

open MeasureTheory Real Finset Filter Set
open scoped Topology
noncomputable section
namespace Irregular

theorem periodic_energy {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 R)))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hr : Measurable ρ)
    (hb : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 ≤ ρ x ∧ ρ x ≤ M)
    {h : ℝ → ℂ} (hp : Function.Periodic h 1)
    (hh : MemLp h 2 (volume.restrict (Ioc 0 1))) (hz : unitCoeff h 0 = 0)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ i : ℤ, i ≠ 0 → ‖unitCoeff h i‖ ≤ D / |(i:ℝ)|)
    (s : ℝ) :
    IntegrableOn (fun x => ρ x * ‖response R f h s x‖^2) (Ioc a b) ∧
    (∫ x in Ioc a b, ρ x * ‖response R f h s x‖^2) ≤
      (∑' i : ℤ, decayWeight D i)^2 * (M * exp (-s)) * ∫ y in (0:ℝ)..R, ‖f y‖^2 := by
  refine response_fatou hR hf ha hab hm hr hb activeModes active_ne (unitCoeff h) hD hd s h ?_
  intro x hx
  exact response_L2_limit hR hf (g:=fun n => wave (activeModes n) (unitCoeff h))
    (fun n => wave_periodic _ _) hp (fun n => wave_L2 _ _) hh (unit_L2_limit hh hz) s hx

def logSignal (F h : ℝ → ℂ) (s x : ℝ) (u : ℝ) := h (exp (s+u)*x) * F u

theorem log_signal_int {L : ℝ} {F h : ℝ → ℂ}
    (hf : MemLp (logInput F) 2 (volume.restrict (Ioc 0 (exp L))))
    (hp : Function.Periodic h 1) (hh : MemLp h 2 (volume.restrict (Ioc 0 1)))
    (s : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (logSignal F h s x) (Iic L) := by
  have h2 := periodic_dilation_memLp hp hh (exp_pos L) (mul_pos (exp_pos s) hx)
  have hi : IntegrableOn (fun y => h (exp s*x*y) * logInput F y)
      (Ioc 0 (exp L)) := h2.integrable_mul hf
  rw [← image_exp_Iic,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Iic
    (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn] at hi
  apply hi.congr
  filter_upwards with u
  simp only [logSignal,logInput,log_exp,abs_of_pos (exp_pos u),Complex.real_smul,exp_add]
  rw [show exp s*exp u*x = exp s*x*exp u by ring]
  have he : (exp u:ℂ) ≠ 0 := by exact_mod_cast (exp_pos u).ne'
  field_simp

end Irregular
