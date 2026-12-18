import QuietWindow

open MeasureTheory ProbabilityTheory Set Real Finset
noncomputable section
namespace Irregular

private lemma floor_tail {b : ℝ} (hb : 2 ≤ b) :
    normalTail (√(⌊b^2⌋:ℝ)) ≤ (exp 2+1) * normalTail b := by
  have hb' : 0 ≤ b := by linarith
  have hf : 0 ≤ (⌊b^2⌋:ℝ) := by exact_mod_cast (Int.floor_nonneg.mpr (sq_nonneg b))
  have hs := Real.sqrt_le_iff.mpr (And.intro hb' (Int.floor_le (b^2)))
  have hi := normal_interval_cost (Real.sqrt_nonneg _) hs
    (show b^2 - (√(⌊b^2⌋:ℝ))^2 ≤ 1 by
      rw [Real.sq_sqrt hf]
      linarith [Int.lt_floor_add_one (b^2)])
  rw [mul_one] at hi
  unfold normalTail
  rw [add_mul,one_mul]
  conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi hs]
  exact (measureReal_union_le _ _).trans (add_le_add hi le_rfl)

/-- Keep the lower threshold real, absorbing the shift caused by the
integer cell level into a universal constant. -/
theorem window_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (s : Finset ι) (z x : ι → ℝ) {a b L : ℝ},
      2 ≤ b → 0 ≤ L → (∀ i ∈ s, b ≤ z i) →
      (∀ i ∈ s, a ≤ x i ∧ x i ≤ a+L) →
      gaussianCells s z x ≤ C * (2+b^2*L) * normalTail b := by
  obtain ⟨C,hC,h⟩ := quiet_window_bound
  refine ⟨C*(exp 2+1),by positivity,?_⟩
  intro ι s z x a b L hb hL hz hx
  have hH : 1 ≤ ⌊b^2⌋ := Int.le_floor.mpr (by push_cast; nlinarith)
  have hs : √(⌊b^2⌋:ℝ) ≤ b := Real.sqrt_le_iff.mpr ⟨by linarith,Int.floor_le _⟩
  refine (h s z x hL hH (fun i hi => hs.trans (hz i hi)) hx).trans ?_
  have hu := add_le_add_right (mul_le_mul_of_nonneg_right (Int.floor_le (b^2)) hL) 2
  have ht : C * (2+(⌊b^2⌋:ℝ)*L) ≤ C * (2+b^2*L) :=
    mul_le_mul_of_nonneg_left hu hC.le
  exact (mul_le_mul ht (floor_tail hb) (normalTail_nonneg _) (by positivity)).trans_eq (by ring)

/-- For a window of width at most the inverse squared barrier height,
one Gaussian tail pays for all occupied cells. -/
theorem narrow_window_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (s : Finset ι) (z x : ι → ℝ) {a b L : ℝ},
      2 ≤ b → 0 ≤ L → b^2*L ≤ 1 → (∀ i ∈ s, b ≤ z i) →
      (∀ i ∈ s, a ≤ x i ∧ x i ≤ a+L) →
      gaussianCells s z x ≤ C * normalTail b := by
  obtain ⟨C,hC,h⟩ := window_tail_bound
  refine ⟨C*3,by positivity,?_⟩
  intro ι s z x a b L hb hL hw hz hx
  exact (h s z x hb hL hz hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le)
      (normalTail_nonneg b))

private lemma point_weight (z : ℝ) :
    normalTail 1 * normalTail z ≤ normalTail (√(cellLevel z:ℝ)) := by
  have hu (v : ℝ) : normalTail v ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  by_cases hz : 1 ≤ z
  · refine (mul_le_of_le_one_left (normalTail_nonneg z) (hu 1)).trans ?_
    apply normalTail_antitone
    have hp : 0 ≤ z := by linarith
    rw [Real.sqrt_le_iff,cellLevel,max_eq_left hp,Int.cast_max,Int.cast_one]
    exact ⟨hp,max_le (by nlinarith) (Int.floor_le _)⟩
  · have h : max z 0 ≤ 1 := max_le (le_of_not_ge hz) zero_le_one
    have he : (max z 0)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (le_max_right z 0) h 2
    have hl : cellLevel z = 1 := by
      have hb := Int.floor_mono he
      rw [Int.floor_one] at hb
      exact max_eq_left hb
    rw [hl,Int.cast_one,Real.sqrt_one]
    exact mul_le_of_le_one_right (normalTail_nonneg 1) (hu z)

/-- A single tested date contributes at least a constant times its
Gaussian tail. The comparison includes negative barriers, which are
all assigned to level one. -/
theorem window_point_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (s : Finset ι) (z x : ι → ℝ) (t : ι),
      t ∈ s → normalTail (z t) ≤ C * gaussianCells s z x := by
  have hp : 0 < normalTail 1 := by
    have h := tailLead_pos
    exact lt_of_lt_of_le (by positivity) (mills_lower le_rfl)
  refine ⟨(normalTail 1)⁻¹,by positivity,?_⟩
  intro ι s z x t ht
  rw [le_inv_mul_iff₀ hp]
  refine (point_weight _).trans ?_
  unfold gaussianCells cellMass
  exact single_le_sum (f := fun c : ℤ × ℤ => normalTail (√(c.1:ℝ)))
    (fun _ _ => normalTail_nonneg _)
    (show oneCell (z t) (x t) ∈ occupiedCells s z x from mem_image_of_mem _ ht)

end Irregular
