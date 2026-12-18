import WalkState
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory Set Real Finset
noncomputable section
namespace Lacunary

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

private lemma exp_remainder_two {u : ℝ} (hu : |u| ≤ 1) :
    exp u ≤ 1 + u + u^2 := by
  have h := (abs_le.mp (Real.exp_bound hu (by decide : 0 < 2))).2
  norm_num [Finset.sum_range_succ, Nat.factorial,sq_abs] at h
  nlinarith

private lemma bounded_exp_integrable {R t : ℝ} (ht : 0 ≤ t)
    {Y : Ω → ℝ} (hm : Measurable Y) (hb : ∀ᵐ ω ∂P, |Y ω| ≤ R) :
    Integrable (fun ω => exp (t * Y ω)) P := by
  refine Integrable.of_bound (by fun_prop) (exp (t*R)) ?_
  filter_upwards [hb] with ω hω
  rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) ht

/-- Subgaussian estimate with twice the optimal variance proxy.
The bound holds also beyond the moderate-deviation regime. -/
theorem bounded_step_mgf {R t : ℝ} (ht : 0 ≤ t)
    {Y : Ω → ℝ} (hm : Measurable Y) (hb : ∀ᵐ ω ∂P, |Y ω| ≤ R)
    (hz : ∫ ω, Y ω ∂P = 0) :
    mgf Y P t ≤ exp ((t * R)^2) := by
  have hI := bounded_exp_integrable P ht hm hb
  by_cases h : t * R ≤ 1
  · have hY : Integrable Y P := Integrable.of_bound hm.aestronglyMeasurable R (by
      simpa only [Real.norm_eq_abs] using hb)
    have hlin := (integrable_const (μ := P) (1+(t*R)^2)).add (hY.const_mul t)
    have hle : (fun ω => exp (t*Y ω)) ≤ᵐ[P] fun ω => (1+(t*R)^2) + t*Y ω := by
      filter_upwards [hb] with ω hω
      have htR : |t*Y ω| ≤ t*R := by
        rw [abs_mul,abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left hω ht
      have hs := pow_le_pow_left₀ (abs_nonneg _) htR 2
      rw [sq_abs] at hs
      linarith [exp_remainder_two (htR.trans h)]
    refine le_trans (integral_mono_ae hI hlin hle) ?_
    simp only [Pi.add_apply,integral_add (integrable_const _) (hY.const_mul t),
      integral_const,probReal_univ,one_smul,integral_const_mul,hz,mul_zero,add_zero]
    linarith [add_one_le_exp ((t*R)^2)]
  · have hle : (fun ω => exp (t*Y ω)) ≤ᵐ[P] fun _ => exp ((t*R)^2) := by
      filter_upwards [hb] with ω hω
      rw [exp_le_exp]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) ht).trans
        (by nlinarith)
    simpa [mgf] using integral_mono_ae hI (integrable_const _) hle

/-- Uniform in j, no identical-distribution hypothesis required. -/
theorem bounded_walk_tail (Z : ℕ → Ω → ℝ) {R : ℝ} (hr : 0 < R)
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hb : ∀ i, ∀ᵐ ω ∂P, |Z i ω| ≤ R) (hz : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {j : ℕ} (hj : 0 < j) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ walkState Z j ω} ≤ exp (-(x^2/(4*R^2))) := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  let t := x/(2*R^2*√(j:ℝ))
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : {ω | x ≤ walkState Z j ω} =
      {ω | x*√(j:ℝ) ≤ (∑ i ∈ range j, Z i) ω} := by
    ext ω
    simp only [mem_ofPred_eq,walkState,le_div_iff₀ (sqrt_pos_of_pos hp),Finset.sum_apply]
  rw [hs]
  have hg := hi.integrable_exp_mul_sum hm (s := range j)
    (fun i _ => bounded_exp_integrable P ht (hm i) (hb i))
  refine le_trans (measure_ge_le_exp_mul_mgf _ ht hg) ?_
  rw [hi.mgf_sum hm]
  have he := prod_le_prod₀ (s := range j) (fun _ _ => mgf_nonneg)
    (fun i _ => bounded_step_mgf P ht (hm i) (hb i) (hz i))
  rw [prod_const,card_range,← Real.exp_nat_mul] at he
  refine le_trans (mul_le_mul_of_nonneg_left he (exp_pos _).le) ?_
  rw [← exp_add]
  apply le_of_eq
  congr 1
  unfold t
  field_simp
  nlinarith [sq_sqrt hp.le]

theorem bounded_walk_tail_abs (Z : ℕ → Ω → ℝ) {R : ℝ} (hr : 0 < R)
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hb : ∀ i, ∀ᵐ ω ∂P, |Z i ω| ≤ R) (hz : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {j : ℕ} (hj : 0 < j) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ |walkState Z j ω|} ≤ 2 * exp (-(x^2/(4*R^2))) := by
  let Y (i : ℕ) (ω : Ω) := -Z i ω
  have he (ω : Ω) : walkState Y j ω = -walkState Z j ω := by
    simp [walkState,Y,neg_div]
  have h : {ω | x ≤ |walkState Z j ω|} ⊆ {ω | x ≤ walkState Z j ω} ∪
      {ω | x ≤ walkState Y j ω} := by
    intro ω hω
    change x ≤ |walkState Z j ω| at hω
    change x ≤ walkState Z j ω ∨ x ≤ walkState Y j ω
    rw [he]
    exact le_abs.mp hω
  have hY : iIndepFun Y P := hi.comp (fun _ z => -z) (fun _ => measurable_id.neg)
  have hzY (i : ℕ) : ∫ ω, Y i ω ∂P = 0 := by simp [Y,integral_neg,hz]
  have hbY (i : ℕ) : ∀ᵐ ω ∂P, |Y i ω| ≤ R := by simpa [Y] using hb i
  rw [two_mul]
  exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans (add_le_add
    (bounded_walk_tail P Z hr hm hi hb hz hj hx)
    (bounded_walk_tail P Y hr (fun i => (hm i).neg) hY hbY hzY hj hx)))

theorem walk_second_moment (Z : ℕ → Ω → ℝ) {R : ℝ}
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hb : ∀ i, ∀ᵐ ω ∂P, |Z i ω| ≤ R) (hz : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (hv : ∀ i, ∫ ω, (Z i ω)^2 ∂P = 1) {j : ℕ} (hj : 0 < j) :
    (∫ ω, (walkState Z j ω)^2 ∂P) = 1 := by
  have hL (i : ℕ) : MemLp (Z i) 2 P := MemLp.of_bound
    (hm i).aestronglyMeasurable R (by simpa [Real.norm_eq_abs] using hb i)
  have hmean : (∫ ω, (∑ i ∈ range j, Z i) ω ∂P) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hL i).integrable (by norm_num))]
    simp [hz]
  have hvar (i : ℕ) : variance (Z i) P = 1 := by
    rw [variance_eq_integral (hm i).aemeasurable]
    simp [hz,hv]
  have hsum := IndepFun.variance_sum (s := range j)
    (fun i _ => hL i) (fun _ _ _ _ hij => hi.indepFun hij)
  have hmeas : Measurable (∑ i ∈ range j, Z i) := by
    rw [show (∑ i ∈ range j, Z i) = fun ω => ∑ i ∈ range j, Z i ω from
      funext fun ω => Finset.sum_apply ω _ _]
    exact Finset.measurable_sum _ (fun i _ => hm i)
  rw [variance_eq_integral hmeas.aemeasurable] at hsum
  simp only [Finset.sum_apply] at hmean
  simp only [hmean,sub_zero,hvar,sum_const,card_range,nsmul_eq_mul,mul_one,Finset.sum_apply] at hsum
  simp only [walkState,div_pow,sq_sqrt (Nat.cast_nonneg j)]
  rw [integral_div,hsum]
  exact div_self (by positivity)

end Lacunary
