import CycleCutoffs
import ScaleIntegral
import CycleError

open MeasureTheory Real Set Finset Lacunary
noncomputable section
namespace BoundaryControls

/-- Deleting the factor u from the normalized scale bound fails at u = 4. -/
theorem missing_factor : ¬ |ouScale 4 / exp (4^2/2) - 1| ≤ (4:ℝ)/4^2 := by
  intro h
  have hh := (abs_le.mp (ouScale_bound (by norm_num : (0:ℝ) < 4))).2
  rw [mul_div_assoc] at hh
  linarith [(abs_le.mp h).1]

/-- The count is a cardinality rather than the last index. -/
theorem extra_site : cycleCount 1 4 1 ≤ cycleCount 1 4 1 ∧
    ¬ (1 + (cycleCount 1 4 1:ℝ)*1 ≤ 4) :=
  ⟨le_rfl, (cycle_count_iff (by norm_num : (1:ℝ) ≤ 4) (by norm_num : (0:ℝ) < 1)
    _).not.mp (lt_irrefl _)⟩

/-- Strengthening the exponential decay to exp(-u²) is false. -/
theorem fast_decay : ¬ ouScale (4/2) / ouScale 4 ≤ 8 * exp (-(4^2)) := by
  have a := (abs_le.mp (ouScale_reciprocal (le_refl 2))).2
  have b := (abs_le.mp (ouScale_bound (by norm_num : (0:ℝ) < 4))).2
  have h2 := ouScale_pos (by norm_num : (0:ℝ) < 2)
  have h4 := ouScale_pos (by norm_num : (0:ℝ) < 4)
  have ha : exp 2 ≤ 4*ouScale 2 := by
    norm_num at a
    have := (div_le_iff₀ (show 0 < 2*ouScale 2 by positivity)).mp
      (show exp 2 / (2*ouScale 2) ≤ 2 by linarith)
    linarith
  have hb : 4*ouScale 4 ≤ (5/4)*exp 8 := by
    norm_num at b
    exact (div_le_iff₀ (exp_pos _)).mp (by linarith)
  intro h
  norm_num at h
  rw [exp_neg] at h
  have h' : ouScale 2 * exp 16 ≤ 8*ouScale 4 := by
    field_simp at h
    linarith
  have hh := mul_le_mul_of_nonneg_right ha (exp_pos 16).le
  rw [← exp_add,show (2:ℝ)+16=8+10 by norm_num,exp_add] at hh
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 10) (exp_pos 8).le,exp_pos 8]

/-- With one cycle of hazard 1/2, restoration of probability 1/2 may
leave survival equal to one. The exceptional term must be rescaled. -/
theorem unscaled_exception :
    ((1:ℝ)-1/2)-1/2 ≤ 1 ∧ (1:ℝ) ≤ (1-1/2)+1/2 ∧
    ¬ (1:ℝ) * exp (1/2) ≤ exp 0 + 1/2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [exp_zero,one_mul]
  linarith [add_one_lt_exp (by norm_num : (1/2:ℝ) ≠ 0)]

private def G : CycleWindow where
  a := 0
  b := 6
  μ := 1
  d := 1
  m := 4
  n := 8
  f := fun _ => 0
  κ := 0
  η := 1
  ζ := 0
  wide := by rw [exp_zero]; linarith [add_one_le_exp 6]
  step := by norm_num
  scale := le_rfl
  order := by decide
  inner := by norm_num
  outer := by norm_num
  osc := by intros; norm_num

private def t (i : ℕ) : ℝ := 2+i
private def X (s : ℝ) : ℝ := if s < 2 then 0 else -1
private def Y (j : ℕ) : ℝ := if j = 1 then 1 else 0

/-- Without an initial-leg condition all outer-cycle tests may pass
even when the first integer sample violates the boundary. -/
theorem initial_counterexample :
    (∀ j, G.sample j → |(0:ℝ)| ≤ G.κ) ∧ G.starts t ∧ G.near X Y ∧
    G.peaks t (fun _ => -1) X ∧ (∀ i < G.n, (-1:ℝ) ≤ G.level i (-G.shift)) ∧
    ¬ G.initial t X ∧ ¬ G.survives Y (fun _ => 0) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro j _
    simp [G]
  · intro i _
    simp [G,t]
  · intro s _ j _ h
    by_cases hj : j = 1
    · subst j
      have hs : s < 2 := by
        norm_num at h
        linarith [add_one_le_exp s,(abs_le.mp h).2]
      simp [X,hs,G,Y]
    · by_cases hs : s < 2 <;> simp [X,hs,G,Y,hj]
  · intro i _
    have hi : 2 ≤ t i := le_add_of_nonneg_right (by positivity)
    constructor
    · exact ⟨t i,⟨le_rfl,by unfold t; push_cast; linarith⟩,ite_eq_right (not_lt.mpr hi)⟩
    · rintro _ ⟨s,h,rfl⟩
      exact le_of_eq (ite_eq_right (not_lt.mpr (hi.trans h.1)))
  · intro i _
    norm_num [G,CycleWindow.level,CycleWindow.shift]
  · intro h
    have h' := h 0 (by norm_num [G]) (by norm_num [t])
    norm_num [G,X] at h'
  · intro h
    have h' := h 1 (by
      simp only [CycleWindow.sample,G,exp_zero,Nat.cast_one]
      exact ⟨le_rfl,one_le_exp_iff.mpr (by norm_num)⟩)
    norm_num [Y,G] at h'

/-- With a constant delay 2 and d = 1, the clock already fails at
index zero. The variance contribution alone is zero at horizon zero. -/
theorem delay_counterexample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : ℕ → Ω → ℝ) (m V : ℝ) :
    ¬ P.real {ω | ∃ i ≤ (0:ℕ), 2 * (1:ℝ) ≤
      |(2 + ∑ j ∈ range i, U j ω) - i*m|} ≤ (0:ℝ) * V / 1^2 := by
  have he : {ω | ∃ i ≤ (0:ℕ), 2 * (1:ℝ) ≤
      |(2 + ∑ j ∈ range i, U j ω) - i*m|} = Set.univ := by
    ext ω
    exact iff_of_true ⟨0,le_rfl,by norm_num⟩ trivial
  rw [he,probReal_univ]
  norm_num

end BoundaryControls

#print axioms BoundaryControls.missing_factor
#print axioms BoundaryControls.extra_site
#print axioms BoundaryControls.fast_decay
#print axioms BoundaryControls.unscaled_exception
#print axioms BoundaryControls.initial_counterexample
#print axioms BoundaryControls.delay_counterexample
