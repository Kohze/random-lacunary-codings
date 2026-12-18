import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem independent_absolute_tail {Y : ℕ → Ω → ℝ} {c : NNReal} (hc : 0 < c)
    (hi : iIndepFun Y μ) (hm : ∀ i, HasSubgaussianMGF (Y i) c μ)
    (s : Finset ℕ) {T : ℝ} (_ht : 0 < T) (hs : (s.card : ℝ) ≤ 2*T)
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x < |∑ i ∈ s, Y i ω|} ≤ 2 * exp (-(x^2)/(4*c*T)) := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h,not_lt.mpr hx.le, (exp_pos _).le]
  have hg := HasSubgaussianMGF.sum_of_iIndepFun hi (s := s)
    (c := fun _ => c) (fun i _ => hm i)
  let F := fun ω => ∑ i ∈ s, Y i ω
  have hu : {ω | x < |F ω|} ⊆ {ω | x ≤ F ω} ∪ {ω | x ≤ (-F) ω} := by
    intro ω hw
    change x < |F ω| at hw
    rcases lt_abs.mp hw with a|a
    · exact Or.inl a.le
    exact Or.inr (show x ≤ -(F ω) by linarith)
  refine (measureReal_mono hu).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hg.measure_ge_le hx.le) (hg.neg.measure_ge_le hx.le)).trans ?_))
  rw [← two_mul, sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
  have hn := card_pos.mpr h
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  rw [neg_div,neg_div,neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hs hc'.le]

/-- A common interval can be enlarged to have strictly positive width. -/
theorem bounded_absolute_tail {Y : ℕ → Ω → ℝ} {m a b : ℝ} (hab : a < b)
    (hi : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc a b)
    (he : ∀ i, (∫ ω, Y i ω ∂μ) = m) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : Finset ℕ, ∀ T : ℝ, 0 < T → (s.card : ℝ) ≤ 2*T →
      ∀ x : ℝ, 0 < x →
        μ.real {ω | x < |∑ i ∈ s, (Y i ω - m)|} ≤ 2 * exp (-(x^2)/(D*T)) := by
  let c : NNReal := ((‖b - a‖₊ / 2) ^ 2)
  have hc : 0 < c := by
    have h : 0 < ‖b-a‖₊ := nnnorm_pos.mpr (sub_ne_zero.mpr hab.ne')
    unfold c
    positivity
  have hh : iIndepFun (fun i ω => Y i ω - m) μ :=
    hi.comp (fun _ x => x - m) (fun _ => measurable_id.sub_const _)
  have hg (i : ℕ) : HasSubgaussianMGF (fun ω => Y i ω - m) c μ := by
    rw [← he i]
    exact hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (hb i)
  exact ⟨4*c,by positivity,fun s _ ht hs _ hx =>
    independent_absolute_tail hc hh hg s ht hs hx⟩

end Irregular
