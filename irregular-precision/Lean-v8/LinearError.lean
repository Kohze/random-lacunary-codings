import MaskedSeries

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

/-- Uniform linear envelope, including the finitely many initial dates. -/
theorem affine_envelope (f : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ᶠ t in atTop, |f t| ≤ b * (t:ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |f t| ≤ b * (t:ℝ) + C := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  obtain ⟨k,_,hk⟩ := exists_max_image (range (m+1)) (fun t => |f t|) (by simp)
  refine ⟨|f k|,abs_nonneg _,?_⟩
  intro t
  by_cases hmt : m ≤ t
  · exact (hm _ hmt).trans (le_add_of_nonneg_right (abs_nonneg _))
  exact (hk _ (mem_range.mpr (by omega))).trans (le_add_of_nonneg_left (by positivity))

def driftTrace (q : Resets) (O : Set ℕ) (I χ : ℝ) (u : Eligible q) :=
  cumulativeTrace (exactCalendar q u)
    (fun t => I * observationCount O t) (fun t => χ*t)

def driftScore (q : Resets) (O : Set ℕ) (I χ : ℝ) (u : Eligible q) :=
  value (exactCalendar q u).test (driftTrace q O I χ u)

def randomScore (q : Resets) (O : Set ℕ) (I v χ τ : ℝ) (x : ℕ → ℝ) (u : Eligible q) :=
  value (exactCalendar q u).test
    (walkTrace (exactCalendar q u) (observationCount O) I (√v) τ (fun t => χ*t) x)

theorem affine_pair_error (q : Resets) (O : Set ℕ) (I v χ τ : ℝ)
    (x : ℕ → ℝ) {C b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ t, |√v * streamWalk 0 x (observationCount O t)| ≤ b * (t:ℝ) + C)
    (hs : ∀ t, |τ * streamWalk 1 x t| ≤ b * (t:ℝ) + C)
    (u : Eligible q) :
    |randomScore q O I v χ τ x u - driftScore q O I χ u| ≤
      (∑ k ∈ longBlocks q u.val.2, 3 * (b * (lastDate q k : ℝ) + C)) +
        3 * (b * (2 * (firstTest q u : ℝ)) + C) := by
  let F := fun t => observed (observationCount O) I (√v) (streamWalk 0 x) t
  let G := fun t => I * observationCount O t
  let H := fun t : ℕ => χ*t + τ * streamWalk 1 x t
  have hd (s t : ℕ) (R : ℝ) (h₁ : (s:ℝ) ≤ R) (h₂ : (t:ℝ) ≤ R) :
      |(F t - F s) - (G t - G s)| + |H t - χ*t| ≤ 3*(b*R+C) := by
    have hfg (j : ℕ) (hj : (j:ℝ) ≤ R) : |F j - G j| ≤ b*R+C := by
      unfold F G observed
      rw [add_sub_cancel_left]
      exact (hf _).trans (add_le_add_left (mul_le_mul_of_nonneg_left hj hb) _)
    have he : |H t - χ*t| ≤ b*R+C := by
      unfold H
      rw [add_sub_cancel_left]
      exact (hs _).trans (add_le_add_left (mul_le_mul_of_nonneg_left h₂ hb) _)
    rw [sub_sub_sub_comm]
    linarith only [abs_sub (F t-G t) (F s-G s), hfg t h₂, hfg s h₁, he]
  apply near_value
  refine ⟨fun k => 3 * (b * (lastDate q k : ℝ) + C), 3 * (b * (2 * (firstTest q u : ℝ)) + C),
    le_rfl, ?_, ?_⟩
  · intro k hk t ht
    exact hd _ _ _ ((reset_profile q u).prior k hk _ (mem_insert_self _ _))
      ((reset_profile q u).prior k hk _ (mem_insert_of_mem ht))
  · intro t ht
    have h (j) (hj : j ∈ insert (exactCalendar q u).start (exactCalendar q u).test.J.times) :
        (j:ℝ) ≤ 2 * (firstTest q u : ℝ) := by
      have h₀ : (2:ℝ)^u.val.1 ≤ firstTest q u := by exact_mod_cast (firstTest_spec q u).2.1
      exact ((reset_profile q u).terminal j hj).trans (by gcongr)
    change |((F t - F _) - H t) - ((G t - G _) - χ*t)| ≤ _
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (hd _ _ _ (h _ (mem_insert_self _ _)) (h _ (mem_insert_of_mem ht)))

end Irregular
