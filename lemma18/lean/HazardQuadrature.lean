import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Real Set
noncomputable section
namespace Lacunary

private lemma on_segment_bound {f g : ℝ → ℝ} {a b x y K : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc a b, |g t| ≤ K)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ K * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := g) (C := K)
      (fun t ht => (hf t ht).hasDerivWithinAt)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hg t ht) hy hx

private lemma left_grid_integral_error {F f : ℝ → ℝ} {a μ D : ℝ} (n : ℕ)
    (hμ : 0 < μ) (hD : 0 ≤ D)
    (hF : ∀ t ∈ Icc a (a+n*μ), HasDerivAt F (f t) t)
    (hlip : ∀ x ∈ Icc a (a+n*μ), ∀ y ∈ Icc a (a+n*μ), |f x - f y| ≤ D * |x-y|) :
    |(∑ i ∈ Finset.range n, μ * f (a+i*μ)) - (F (a+n*μ) - F a)| ≤
      (n:ℝ) * (D * μ^2) := by
  let s (i : ℕ) := a + i*μ
  have hs : Monotone s := fun i j hij =>
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hμ.le) _
  have hs0 : s 0 = a := by simp [s]
  have hcell (i : ℕ) (hi : i ∈ Finset.range n) :
      |μ * f (s i) - (F (s (i+1)) - F (s i))| ≤ D * μ^2 := by
    have hstep : s (i+1) - s i = μ := by simp [s]; ring
    have hinc : s i < s (i+1) := sub_pos.mp (hstep.symm ▸ hμ)
    have hleft : a ≤ s i := hs0 ▸ hs (Nat.zero_le i)
    have hsub : Icc (s i) (s (i+1)) ⊆ Icc a (a+n*μ) :=
      Icc_subset_Icc hleft (hs (Finset.mem_range.mp hi))
    have hx : s i ∈ Icc a (a+n*μ) := hsub ⟨le_rfl, hinc.le⟩
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F f hinc
      (fun x hx' => (hF x (hsub hx')).continuousAt.continuousWithinAt)
      (fun x hx' => hF x (hsub (Ioo_subset_Icc_self hx')))
    rw [hstep] at he
    have hprod := (eq_div_iff hμ.ne').mp he
    have ht' := hlip _ hx _ (hsub (Ioo_subset_Icc_self ht))
    have hd : |s i - t| ≤ μ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      exact (sub_le_sub_right ht.2.le _).trans_eq hstep
    rw [← hprod, mul_comm μ, ← sub_mul, abs_mul, abs_of_pos hμ]
    calc
      _ ≤ D * μ * μ :=
        mul_le_mul_of_nonneg_right (ht'.trans (mul_le_mul_of_nonneg_left hd hD)) hμ.le
      _ = _ := by ring
  have hsum := Finset.sum_range_sub (fun i => F (s i)) n
  change _ = F (s n) - F (s 0) at hsum
  rw [hs0] at hsum
  change |(∑ i ∈ Finset.range n, μ * f (s i)) - (F (s n) - F a)| ≤ _
  rw [← hsum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum hcell

/-- Left endpoint quadrature for the integrated moving hazard. The grid
may undershoot or overshoot the right endpoint, and may be empty. -/
theorem hazard_quadrature {w : ℝ → ℝ} (hw : Continuous w)
    {a b μ D M : ℝ} (n : ℕ) (ha : 0 < a) (hab : a ≤ b) (hμ : 0 < μ) (hD : 0 ≤ D)
    (hmax : ∀ x ∈ Icc a (max b (a+n*μ)), |w (log x) / x| ≤ M)
    (hlip : ∀ x ∈ Icc a (a+n*μ), ∀ y ∈ Icc a (a+n*μ),
      |w (log x) / x - w (log y) / y| ≤ D * |x-y|) :
    |(∑ i ∈ Finset.range n, μ / log 2 * (w (log (a+i*μ)) / (a+i*μ))) -
      (∫ v in log a..log b, w v) / log 2| ≤
      ((n:ℝ)*(D*μ^2) + M*|a+n*μ-b|) / log 2 := by
  let F (t : ℝ) := ∫ v in log a..log t, w v
  let f (t : ℝ) := w (log t) / t
  have hF (x : ℝ) (hx : a ≤ x) : HasDerivAt F (f x) x := by
    have hp := intervalIntegral.integral_hasDerivAt_right
      (hw.intervalIntegrable (log a) (log x))
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
    simpa only [F, f, Function.comp_def, div_eq_mul_inv] using
      hp.comp x (Real.hasDerivAt_log (ha.trans_le hx).ne')
  have hz : F a = 0 := by simp [F]
  have hl := left_grid_integral_error (F := F) (f := f) n hμ hD
    (fun x hx => hF x hx.1) hlip
  rw [hz, sub_zero] at hl
  have hendpoint := on_segment_bound (f := F) (g := f)
    (fun x hx => hF x hx.1) hmax
    (show a+n*μ ∈ Icc a (max b (a+n*μ)) from
      ⟨le_add_of_nonneg_right (by positivity), le_max_right _ _⟩)
    (show b ∈ Icc a (max b (a+n*μ)) from ⟨hab, le_max_left _ _⟩)
  have he : (∑ i ∈ Finset.range n, μ / log 2 * f (a+i*μ)) =
      (∑ i ∈ Finset.range n, μ * f (a+i*μ)) / log 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
  change |(∑ i ∈ Finset.range n, μ / log 2 * f (a+i*μ)) - F b / log 2| ≤ _
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  rw [he, ← sub_div, abs_div, abs_of_pos h2]
  exact div_le_div_of_nonneg_right
    ((abs_sub_le _ (F (a+n*μ)) _).trans (add_le_add hl hendpoint)) h2.le

/-- The derivative of the transformed density is
`(w' (log x) - w (log x))/x^2`. Uniform bounds on the schedule
and its derivative therefore supply both quadrature error constants. -/
theorem hazard_quadrature_of_deriv {w w' : ℝ → ℝ} (hw : Continuous w)
    {a b μ D M : ℝ} (n : ℕ) (ha : 0 < a) (hab : a ≤ b) (hμ : 0 < μ)
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hmax : ∀ x ∈ Icc a (max b (a+n*μ)), |w (log x)| ≤ M)
    (hder : ∀ x ∈ Icc a (a+n*μ), HasDerivAt w (w' (log x)) (log x) ∧ |w' (log x)| ≤ D) :
    |(∑ i ∈ Finset.range n, μ / log 2 * (w (log (a+i*μ)) / (a+i*μ))) -
      (∫ v in log a..log b, w v) / log 2| ≤
      ((n:ℝ)*((D+M)/a^2*μ^2) + M/a*|a+n*μ-b|) / log 2 := by
  let f (x : ℝ) := w (log x) / x
  let g (x : ℝ) := (w' (log x) - w (log x)) / x^2
  have hf (x : ℝ) (hx : x ∈ Icc a (a+n*μ)) : HasDerivAt f (g x) x := by
    have hp := (ha.trans_le hx.1).ne'
    have h := ((hder x hx).1.comp x (Real.hasDerivAt_log hp)).div (hasDerivAt_id x) hp
    simpa only [f, g, Pi.div_def, Function.comp_def, id_eq, mul_assoc,
      inv_mul_cancel₀ hp, mul_one] using h
  have hg (x : ℝ) (hx : x ∈ Icc a (a+n*μ)) : |g x| ≤ (D+M)/a^2 := by
    have h1 := hmax x ⟨hx.1, hx.2.trans (le_max_right _ _)⟩
    have h2 := (hder x hx).2
    have h3 : |w' (log x) - w (log x)| ≤ D + M :=
      (abs_sub _ _).trans (add_le_add h2 h1)
    unfold g
    rw [abs_div, abs_of_nonneg (sq_nonneg x)]
    exact div_le_div₀ (by positivity) h3 (by positivity)
      (pow_le_pow_left₀ ha.le hx.1 2)
  apply hazard_quadrature hw n ha hab hμ (D := (D+M)/a^2) (M := M/a) (by positivity)
  · intro x hx
    rw [abs_div, abs_of_pos (ha.trans_le hx.1)]
    exact div_le_div₀ hM (hmax x hx) ha hx.1
  · intro x hx y hy
    exact on_segment_bound hf hg hx hy

end Lacunary
