import ModerateTail
import ExitFlux
import DiscreteBudget
open Set MeasureTheory ProbabilityTheory Real
noncomputable section
namespace Lacunary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : ℕ → Ω → ℝ} {R : ℝ}

/-- Standardized independent increments. Identical laws and an
absolutely continuous increment distribution are unnecessary here. -/
structure StandardWalk (P : Measure Ω) (Z : ℕ → Ω → ℝ) (R : ℝ) : Prop where
  pos : 0 < R
  meas : ∀ i, Measurable (Z i)
  indep : iIndepFun Z P
  bound : ∀ i, ∀ᵐ ω ∂P, |Z i ω| ≤ R
  centered : ∀ i, ∫ ω, Z i ω ∂P = 0
  second : ∀ i, ∫ ω, (Z i ω)^2 ∂P = 1

def tailCost (R v : ℝ) := exp (-(v^2/(4*R^2)))
def jump (j : ℕ) : ℝ := 1 / √((j:ℝ)+1)

theorem jump_square (j : ℕ) : jump j ^ 2 = tick j := by
  unfold jump tick
  rw [div_pow,one_pow,sq_sqrt (by positivity)]

theorem jump_unit (j : ℕ) : 0 < jump j ∧ jump j ≤ 1 := by
  unfold jump
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by
    rw [one_mul,le_sqrt (by norm_num) (by positivity)]
    simp)⟩

theorem jump_le {l j : ℕ} (hl : 0 < l) (hj : l ≤ j) :
    jump j ≤ 1 / √(l:ℝ) := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  exact one_div_le_one_div_of_le (by positivity)
    (sqrt_le_sqrt ((Nat.cast_le.mpr hj).trans (by linarith)))

namespace StandardWalk
variable (W : StandardWalk P Z R)
include W

theorem scaled_state (j : ℕ) : ∀ᵐ ω ∂P, |walkState Z j ω| * jump j ≤ R := by
  filter_upwards [walkState_bound P Z W.bound j] with ω h
  rw [jump,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) W.pos.le)

theorem increment (j : ℕ) :
    ∀ᵐ ω ∂P, |walkState Z (j+1) ω - walkState Z j ω| ≤ 2*R*jump j := by
  have hu := (jump_unit j).2
  have hp := (jump_unit j).1
  have hn : 0 ≤ 1-jump j^2 := by nlinarith
  have hq : √(1-jump j^2) ≤ 1 := (sqrt_le_left zero_le_one).mpr (by nlinarith)
  have hk : 1-√(1-jump j^2) ≤ jump j^2 := by
    nlinarith [sq_sqrt hn,sqrt_nonneg (1-jump j^2)]
  filter_upwards [W.scaled_state j,W.bound j] with ω hx hz
  have he : walkState Z (j+1) ω - walkState Z j ω =
      (√(1-jump j^2)-1)*walkState Z j ω + jump j*Z j ω := by
    rw [walkState_update]
    unfold jump
    ring
  rw [he]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_nonpos (sub_nonpos.mpr hq),neg_sub]
  linarith only [mul_le_mul_of_nonneg_right hk (abs_nonneg (walkState Z j ω)),
    mul_le_mul_of_nonneg_right hx hp.le,mul_le_mul_of_nonneg_left hz hp.le]

variable [IsProbabilityMeasure P]

theorem initial {v : ℝ} (b : ℕ → ℝ) {l : ℕ} (hl : 0 < l) (hv : 0 ≤ v)
    (hb : v ≤ b l) {s : ℝ} (hs : |s| = 1) :
    s*(massAt P Z b l l - 1) ≤ tailCost R v := by
  have ht := bounded_walk_tail P Z W.pos W.meas W.indep W.bound W.centered hl hv
  have hc : (surviving Z b l l)ᶜ ⊆ {ω | v ≤ walkState Z l ω} := by
    intro ω hω
    by_contra hn
    apply hω
    intro i hi
    have he : i = l := by simpa using hi
    exact he.symm ▸ (le_of_not_ge hn).trans hb
  have h := (measureReal_mono hc).trans ht
  rw [measureReal_compl (surviving_measurable Z W.meas b l l),probReal_univ] at h
  unfold massAt tailCost
  refine le_trans (le_abs_self _) ?_
  have hle : P.real (surviving Z b l l) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  rw [abs_mul,hs,one_mul,abs_of_nonpos (sub_nonpos.mpr hle),neg_sub]
  exact h

end StandardWalk
end Lacunary
