import TailHeights
import GaussianCells

open MeasureTheory ProbabilityTheory Real Set
noncomputable section
namespace Irregular

def cellDecay (L : ℝ) := exp (-L/2)/16

theorem cellDecay_pos (L : ℝ) : 0 < cellDecay L := by unfold cellDecay; positivity

def cellStep := (exp 2 + 1)⁻¹

theorem cellStep_pos : 0 < cellStep := by unfold cellStep; positivity

/-- One step in squared height loses at most a fixed factor.
The comparison holds also at nonintegral levels. -/
theorem cell_step_tail {h : ℝ} (hh : 0 ≤ h) :
    cellStep * normalTail (√h) ≤ normalTail (√(h+1)) := by
  have ht := Real.sqrt_le_sqrt (show h ≤ h+1 by linarith)
  have hb := normal_interval_cost (Real.sqrt_nonneg h) ht
    (show (√(h+1))^2 - (√h)^2 ≤ 1 by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hh]; linarith)
  unfold cellStep normalTail
  rw [inv_mul_le_iff₀ (by positivity),add_mul,one_mul]
  conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi ht]
  rw [mul_one] at hb
  exact (measureReal_union_le _ _).trans (add_le_add hb le_rfl)

/-- Translate the higher tail onto the lower one. The likelihood ratio
on the translated ray is largest at its left endpoint. -/
theorem normalTail_sqrt_ratio {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    normalTail (√b) ≤ normalTail (√a) * exp (-(b-a)/2) := by
  let d := √a - √b
  let c := exp (-(b-a)/2)
  have hd : d ≤ 0 := sub_nonpos.mpr (Real.sqrt_le_sqrt hb)
  have hm := gaussianReal_map_add_const (μ := 0) (v := 1) d
  rw [zero_add] at hm
  have hs : Ioi (√b) = (fun x => x + d) ⁻¹' Ioi (√a) := by
    ext x
    change √b < x ↔ √a < x+d
    unfold d
    constructor <;> intro h <;> linarith
  have hx : normalTail (√b) = ∫ y in Ioi (√a), gaussianPDFReal d 1 y := by
    unfold normalTail Measure.real
    rw [hs, ← Measure.map_apply (measurable_id'.add_const d) measurableSet_Ioi,hm,
      gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
    exact integral_nonneg (gaussianPDFReal_nonneg _ _)
  have hy : normalTail (√a) = ∫ y in Ioi (√a), gaussianPDFReal 0 1 y := by
    unfold normalTail Measure.real
    rw [gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
    exact integral_nonneg (gaussianPDFReal_nonneg _ _)
  have huw (y : ℝ) (h : y ∈ Ioi (√a)) :
      gaussianPDFReal d 1 y ≤ c * gaussianPDFReal 0 1 y := by
    have hn := mul_le_mul_of_nonpos_right (show √a ≤ y from le_of_lt h) hd
    unfold d at hn
    simp only [gaussianPDFReal, NNReal.coe_one,mul_one,sub_zero,c,d]
    rw [mul_left_comm (exp (-(b-a)/2)), ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      nlinarith [Real.sq_sqrt ha,Real.sq_sqrt (ha.trans hb)])) (by positivity)
  rw [hx,hy,mul_comm,← integral_const_mul]
  exact setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
    ((integrable_gaussianPDFReal _ _).integrableOn.const_mul c) measurableSet_Ioi huw

private lemma projected_gain {h d L : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (hL : d ≤ L) :
    h + exp (-L/2) * h * d / 4 ≤ 2*h/(1+exp (-d/2)) := by
  have hρ : exp (-d/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs := Real.exp_le_exp.mpr (show -L/2 ≤ -d/2 by linarith)
  have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d/2)) (Real.exp_pos (-d/2)).le
  rw [← Real.exp_add, show -d/2 + d/2 = 0 by ring, Real.exp_zero] at hb
  have he : exp (-L/2) * d / 2 ≤ 1 - exp (-d/2) := by
    linarith [mul_le_mul_of_nonneg_right hs hd]
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hh,
    mul_le_mul_of_nonneg_left hρ (show 0 ≤ exp (-L/2) * h * d by positivity)]

/-- Joint tail bound for the representatives of two occupied cells.
The maximum of the two squared thresholds controls both the level gap
and the logarithmic separation, with no prefactor loss. -/
theorem cell_pair_tail {p h j d L : ℝ} (hh : 1 ≤ h) (hj : h ≤ j)
    (hd : 0 ≤ d) (hL : d ≤ L)
    (h₁ : p ≤ normalTail (√j))
    (h₂ : p ≤ normalTail (√(2*h/(1+exp (-d/2))))) :
    p ≤ normalTail (√h) * exp (-cellDecay L * ((j-h)+h*d)) := by
  let b := max j (2*h/(1+exp (-d/2)))
  have h₀ : 0 ≤ h := by linarith
  have hb : j ≤ b := le_max_left _ _
  have hk : h + exp (-L/2) * h * d / 4 ≤ b :=
    (projected_gain h₀ hd hL).trans (le_max_right _ _)
  have hm : p ≤ normalTail (√b) := by
    unfold b
    rcases le_total j (2*h/(1+exp (-d/2))) with hy | hy
    · rwa [max_eq_right hy]
    · rwa [max_eq_left hy]
  refine (hm.trans (normalTail_sqrt_ratio h₀ (hj.trans hb))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (normalTail_nonneg _)
  apply Real.exp_le_exp.mpr
  have hs : exp (-L/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hu := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hj)
  unfold cellDecay
  linarith only [hu,hb,hk,hj]

end Irregular
