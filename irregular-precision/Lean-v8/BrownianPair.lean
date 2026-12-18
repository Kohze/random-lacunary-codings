import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem brownian_normal {v : ℝ} {Z : Ω → ℝ} (hv : 0 < v)
    (hl : HasLaw Z (gaussianReal 0 v.toNNReal) μ) :
    HasLaw (fun ω => Z ω / √v) (gaussianReal 0 1) μ := by
  have h := gaussianReal_div_const hl (√v)
  have he : NNReal.mk ((√v)^2) (sq_nonneg _) = v.toNNReal := by
    apply NNReal.eq
    exact (Real.sq_sqrt hv.le).trans (Real.coe_toNNReal _ hv.le).symm
  rw [zero_div,he,div_self (by positivity : v.toNNReal ≠ 0)] at h
  exact h

private lemma log_covariance {v w : ℝ} (hv : 0 < v) (hw : v ≤ w) :
    exp (-|log w - log v|/2) = √v/√w := by
  have hp := hv.trans_le hw
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv hw))]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt hv.le,Real.sq_sqrt hp.le,sq,← Real.exp_add,add_halves,
    neg_sub,Real.exp_sub,Real.exp_log hv,Real.exp_log hp]

private lemma projection_variance {v w : ℝ} (hv : 0 < v) (hw : v ≤ w) :
    ((√v)⁻¹ + (√w)⁻¹)^2 * v + ((√w)⁻¹)^2 * (w-v) =
      2*(1+exp (-|log w - log v|/2)) := by
  have hp := hv.trans_le hw
  rw [log_covariance hv hw]
  have hu := Real.sq_sqrt hv.le
  have hu' := Real.sq_sqrt hp.le
  generalize √v = x at *
  generalize √w = y at *
  have hx : x ≠ 0 := by intro h; rw [h] at hu; nlinarith
  have hy : y ≠ 0 := by intro h; rw [h] at hu'; nlinarith
  rw [← hu, ← hu']
  field_simp
  ring

theorem brownian_pair_of_le {Z Y : Ω → ℝ} {v w : ℝ}
    (hv : 0 < v) (hw : v ≤ w)
    (hZ : HasLaw Z (gaussianReal 0 v.toNNReal) μ)
    (hind : IndepFun Z (fun ω => Y ω - Z ω) μ)
    (hinc : HasLaw (fun ω => Y ω - Z ω) (gaussianReal 0 (w-v).toNNReal) μ) :
    HasLaw (fun ω => (Z ω / √v + Y ω / √w) / √(2*(1+exp (-|log w - log v|/2))))
      (gaussianReal 0 1) μ := by
  let a := (√v)⁻¹ + (√w)⁻¹
  let b := (√w)⁻¹
  have ha := gaussianReal_const_mul hZ a
  have hb := gaussianReal_const_mul hinc b
  have hi : IndepFun (fun ω => a * Z ω) (fun ω => b * (Y ω - Z ω)) μ :=
    hind.comp (φ := fun z => a*z) (ψ := fun z => b*z)
      (measurable_const.mul measurable_id') (measurable_const.mul measurable_id')
  have hm := gaussianReal_add_gaussianReal_of_indepFun hi ha hb
  have he : NNReal.mk (a^2) (sq_nonneg _) * v.toNNReal +
      NNReal.mk (b^2) (sq_nonneg _) * (w-v).toNNReal =
      (2*(1+exp (-|log w - log v|/2))).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
      Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ (sub_nonneg.mpr hw),
      Real.coe_toNNReal _ (by positivity)]
    exact projection_variance hv hw
  rw [mul_zero,mul_zero,zero_add,he] at hm
  have hf : (fun ω => Z ω / √v + Y ω / √w) =
      (fun ω => a * Z ω) + (fun ω => b * (Y ω - Z ω)) := by
    funext ω
    simp only [a,b,Pi.add_apply,div_eq_mul_inv]
    ring
  refine brownian_normal (v := 2*(1+exp (-|log w - log v|/2)))
    (Z := fun ω => Z ω / √v + Y ω / √w) (by positivity) ?_
  rw [hf]
  exact ⟨ha.aemeasurable.add hb.aemeasurable,hm⟩

/-- Marginal and forward-increment laws suffice for the normalized
two-point projection on the physical logarithmic clock. This allows
repeated variance values, including the diagonal i = j. -/
theorem brownian_pair (s : Finset ℕ) (X : ℕ → Ω → ℝ) (V : ℕ → ℝ)
    (hp : ∀ i ∈ s, 0 < V i)
    (hl : ∀ i ∈ s, HasLaw (X i) (gaussianReal 0 (V i).toNNReal) μ)
    (hi : ∀ i ∈ s, ∀ j ∈ s, i ≤ j →
      IndepFun (X i) (fun ω => X j ω - X i ω) μ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≤ j →
      HasLaw (fun ω => X j ω - X i ω) (gaussianReal 0 (V j - V i).toNNReal) μ)
    (hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → V i ≤ V j)
    (i : ℕ) (hi' : i ∈ s) (j : ℕ) (hj' : j ∈ s) :
    HasLaw (fun ω => (X i ω / √(V i) + X j ω / √(V j)) /
        √(2*(1+exp (-|log (V j) - log (V i)|/2)))) (gaussianReal 0 1) μ := by
  rcases le_total i j with h|h
  · exact brownian_pair_of_le (hp i hi') (hm i hi' j hj' h) (hl i hi')
      (hi i hi' j hj' h) (hd i hi' j hj' h)
  · simp_rw [add_comm (X i _ / √(V i)) (X j _ / √(V j)),
      abs_sub_comm (log (V j)) (log (V i))]
    exact brownian_pair_of_le (hp j hj') (hm j hj' i hi' h) (hl j hj')
      (hi j hj' i hi' h) (hd j hj' i hi' h)

end Irregular
