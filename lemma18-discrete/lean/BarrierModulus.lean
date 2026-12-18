import CyclePaths
import ScaleBarrier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Real Set
noncomputable section
namespace Lacunary

/-- Conditions for the barrier on a log-time segment, independent of any
choice of cycle cutoffs or probability space. -/
structure BarrierSegment (w : ℝ → ℝ) (a b : ℝ) where
  w' : ℝ → ℝ
  D : ℝ
  ha : 0 < a
  high : 64 ≤ log a
  correction : |ouConstant| ≤ √(log a)
  hD : 0 ≤ D
  growth : ∀ s ∈ Icc a b, 1 ≤ w (log s) ∧ w (log s) ≤ log s
  deriv : ∀ s ∈ Icc a b, HasDerivAt w (w' (log s)) (log s) ∧ |w' (log s)| ≤ D

private lemma log_contract {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |log x - log y| ≤ |x-y| := by
  have h (u v : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) : log u - log v ≤ |u-v| := by
    have hu' : 0 < u := by linarith
    have hv' : 0 < v := by linarith
    rw [← log_div hu'.ne' hv'.ne']
    refine (log_le_sub_one_of_pos (div_pos hu' hv')).trans ?_
    rw [div_sub_one hv'.ne', div_le_iff₀ hv']
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hv)
  have he := h y x hy hx
  rw [abs_sub_comm y x] at he
  exact abs_le.mpr ⟨by linarith,h x y hx hy⟩

namespace BarrierSegment
variable {w : ℝ → ℝ} {a b : ℝ} (S : BarrierSegment w a b)

/-- A bound of order L^(3/2)/T when a is comparable to T and D is of order L². -/
def slope : ℝ := (3+2*S.D)/a/√(log a)

theorem slope_nonneg : 0 ≤ S.slope := by
  have ha := S.ha
  have hd := S.hD
  unfold slope
  positivity

include S in
private lemma high_square {x : ℝ} (hx : x ∈ Icc a b) :
    log a ≤ 2*log x + log (log x) - 2*log (w (log x)) + ouConstant := by
  have hh := log_le_log S.ha hx.1
  have hl : 64 ≤ log x := S.high.trans hh
  have hp : 0 < log x := by linarith
  have ht := sqrt_pos_of_pos hp
  have hlog : log (log x) ≤ √(log x) := by
    have h := log_le_sub_one_of_pos (show 0 < √(log x) / 2 by positivity)
    rw [log_div ht.ne' (by norm_num), log_sqrt hp.le] at h
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hw := log_le_log (by linarith [(S.growth _ hx).1] : 0 < w (log x))
    (S.growth _ hx).2
  have hc := (abs_le.mp (S.correction.trans (sqrt_le_sqrt hh))).1
  nlinarith [sq_sqrt hp.le, sq_nonneg (√(log x)-2)]

theorem lipschitz {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |ouBarrier w x - ouBarrier w y| ≤ S.slope * |x-y| := by
  have hl : 0 < log a := by linarith [S.high]
  have dl (t : ℝ) (ht : t ∈ Icc a b) := Real.hasDerivAt_log (S.ha.trans_le ht.1).ne'
  have dinv (t : ℝ) (ht : t ∈ Icc a b) : |t⁻¹| ≤ 1/a := by
    rw [abs_of_pos (inv_pos.mpr (S.ha.trans_le ht.1)), one_div]
    simpa only [one_div] using one_div_le_one_div_of_le S.ha ht.1
  have hlog : |log x - log y| ≤ 1/a*|x-y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.log) (f' := fun t => t⁻¹) (C := 1/a)
        (fun t ht => (dl t ht).hasDerivWithinAt)
        (fun t ht => by simpa only [Real.norm_eq_abs] using dinv t ht) hy hx
  have dw (t : ℝ) (ht : t ∈ Icc a b) : |S.w' (log t) * t⁻¹| ≤ S.D/a := by
    rw [abs_mul]
    exact (mul_le_mul (S.deriv t ht).2 (dinv t ht) (abs_nonneg _) S.hD).trans_eq
      (by ring)
  have hwork : |w (log x) - w (log y)| ≤ S.D/a*|x-y| := by
    simpa only [Real.norm_eq_abs,Function.comp_apply] using
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := w ∘ Real.log) (f' := fun t => S.w' (log t) * t⁻¹) (C := S.D/a)
        (fun t ht => ((S.deriv t ht).1.comp t (dl t ht)).hasDerivWithinAt)
        (fun t ht => by simpa only [Real.norm_eq_abs] using dw t ht) hy hx
  have hll := (log_contract (by linarith [S.high, log_le_log S.ha hx.1] : 1 ≤ log x)
    (by linarith [S.high, log_le_log S.ha hy.1] : 1 ≤ log y)).trans hlog
  have hww := (log_contract (S.growth _ hx).1 (S.growth _ hy).1).trans hwork
  have hsq : |(ouBarrier w x)^2 - (ouBarrier w y)^2| ≤ (3+2*S.D)/a*|x-y| := by
    unfold ouBarrier
    rw [sq_sqrt (hl.le.trans (S.high_square hx)), sq_sqrt (hl.le.trans (S.high_square hy))]
    rw [show (3+2*S.D)/a*|x-y| = 3*(1/a*|x-y|) + 2*(S.D/a*|x-y|) by ring]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hlog
    obtain ⟨h₃,h₄⟩ := abs_le.mp hll
    obtain ⟨h₅,h₆⟩ := abs_le.mp hww
    exact abs_le.mpr (by constructor <;> linarith)
  have hh : √(log a) ≤ ouBarrier w x + ouBarrier w y :=
    (sqrt_le_sqrt (S.high_square hx)).trans (le_add_of_nonneg_right (sqrt_nonneg _))
  unfold slope
  rw [div_mul_eq_mul_div, le_div_iff₀ (sqrt_pos_of_pos hl)]
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg ((sqrt_nonneg _).trans hh), ← abs_mul, mul_comm, ← sq_sub_sq]
  exact hsq

/-- Supplies the oscillation field of CycleWindow.truncated for the actual barrier. -/
theorem oscillation {d ζ : ℝ} (hz : S.slope * (3*d) ≤ ζ) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x-y| ≤ 3*d → |ouBarrier w x - ouBarrier w y| ≤ ζ := by
  intro x hx y hy hd
  exact (S.lipschitz hx hy).trans
    ((mul_le_mul_of_nonneg_left hd S.slope_nonneg).trans hz)

/-- Comparing a real time to a neighbouring integer after the log time
change costs at most one unit times the Lipschitz bound. -/
theorem sample_modulus {G : CycleWindow} (R : BarrierSegment w G.a b)
    (hb : G.b ≤ b) (hf : G.f = ouBarrier w) (hη : R.slope ≤ G.η/2) :
    ∀ s ∈ Icc G.a G.b, ∀ j, G.sample j → |exp s - j| ≤ 1 →
      |G.f s - G.f (log j)| ≤ G.η/2 := by
  intro s hs j hj h
  have hj0 := (exp_pos _).trans_le hj.1
  have hs' : s ∈ Icc G.a b := ⟨hs.1, hs.2.trans hb⟩
  have hj' : log j ∈ Icc G.a b := ⟨(le_log_iff_exp_le hj0).mpr hj.1,
    ((log_le_iff_le_exp hj0).mpr hj.2).trans hb⟩
  have hu : 1 ≤ exp G.a := one_le_exp_iff.mpr R.ha.le
  have hl := (log_contract (hu.trans (exp_le_exp.mpr hs.1)) (hu.trans hj.1)).trans h
  rw [log_exp] at hl
  rw [hf]
  exact (R.lipschitz hs' hj').trans
    ((mul_le_of_le_one_right R.slope_nonneg hl).trans hη)

end BarrierSegment
end Lacunary
