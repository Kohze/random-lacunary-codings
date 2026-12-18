import NarrowWindow

open Real Finset Filter
noncomputable section
namespace Irregular

theorem cell_union_le {ι : Type*} [DecidableEq ι] (s u v : Finset ι) (z x : ι → ℝ) (h : s ⊆ u ∪ v) :
    gaussianCells s z x ≤ gaussianCells u z x + gaussianCells v z x := by
  classical
  have H : occupiedCells s z x ⊆ occupiedCells u z x ∪ occupiedCells v z x := by
    unfold occupiedCells
    rw [← image_union]
    exact image_mono _ h
  let f := fun c : ℤ × ℤ => normalTail (√(c.1:ℝ))
  have ha : ∀ c, 0 ≤ f c := fun _ => normalTail_nonneg _
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f := f) H (fun c _ _ => ha c))
  unfold gaussianCells cellMass
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun c _ => ha c)

theorem double_barrier_cost {z L : ℝ} (hz : 0 ≤ z) (hL : 0 ≤ L) :
    (2+(2*z)^2*L)*normalTail (2*z) ≤ (2+4*L)*normalTail z := by
  have h := normalTail_sqrt_ratio (sq_nonneg z) (show z^2 ≤ (2*z)^2 by nlinarith)
  rw [Real.sqrt_sq hz,Real.sqrt_sq (by positivity), neg_div,Real.exp_neg,← div_eq_mul_inv] at h
  let g := ((2*z)^2-z^2)/2
  have hg : 1 + z^2 ≤ exp g := by
    refine le_trans ?_ (Real.add_one_le_exp g)
    unfold g
    nlinarith
  have hx : 2+(2*z)^2*L ≤ (2+4*L)*exp g := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2+4*L))
    nlinarith
  exact (mul_le_mul hx h (normalTail_nonneg _) (by positivity)).trans_eq
    (by unfold g; field_simp)

/-- A region of logarithmic width at most z⁻² carries the full cost.
    It suffices that its complement is above twice the target barrier. -/
theorem spike_cost {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s u : Finset ℕ) (p : ℕ) (y x : ℕ → ℝ) (z a b l : ℝ),
      p ∈ s → 2 ≤ z → y p ≤ √(z^2+1) →
      0 ≤ l → z^2*l ≤ 1 →
      (∀ t ∈ s, a ≤ x t ∧ x t ≤ a+L) →
      (∀ t ∈ u, z ≤ y t ∧ b ≤ x t ∧ x t ≤ b+l) →
      (∀ t ∈ s, t ∉ u → 2*z ≤ y t) →
      normalTail z ≤ C*gaussianCells s y x ∧ gaussianCells s y x ≤ C*normalTail z := by
  obtain ⟨C,hC,h⟩ := window_tail_bound
  obtain ⟨D,hD,d⟩ := narrow_window_bound
  obtain ⟨E,hE,e⟩ := window_point_lower
  let F := max (E/cellStep) (D+C*(2+4*L))
  have hst := cellStep_pos
  refine ⟨F,lt_of_lt_of_le (by positivity : 0 < E/cellStep) (le_max_left _ _),?_⟩
  intro s u p y x z a b l hp hz hy hl hw hs hu hv
  have hz' : 0 ≤ z := by linarith
  constructor
  · have h₁ := cell_step_tail (sq_nonneg z)
    rw [Real.sqrt_sq hz'] at h₁
    have h₂ := h₁.trans ((normalTail_antitone hy).trans (e s y x p hp))
    have hn : 0 ≤ gaussianCells s y x := Finset.sum_nonneg fun _ _ => normalTail_nonneg _
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
    rw [div_mul_eq_mul_div, le_div_iff₀ hst,mul_comm]
    exact h₂
  have h₁ := d u y x hz hl hw (fun t ht => (hu t ht).1) (fun t ht => (hu t ht).2)
  have h₂ := h (s \ u) y x (by linarith : 2 ≤ 2*z) hL
    (fun t ht => hv t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2)
    (fun t ht => hs t (mem_sdiff.mp ht).1)
  have h₃ : s ⊆ u ∪ (s \ u) := by
    intro t ht
    by_cases htu : t ∈ u
    · exact mem_union_left _ htu
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ht,htu⟩)
  apply le_trans (cell_union_le s u (s \ u) y x h₃)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right (E/cellStep) (D+C*(2+4*L))) (normalTail_nonneg z))
  rw [add_mul, mul_assoc C]
  rw [mul_assoc C] at h₂
  exact add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left (double_barrier_cost hz' hL) hC.le))

end Irregular
