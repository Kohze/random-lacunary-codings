import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.Integration

/-! Second-moment estimate for overlapping runs of successful windows. -/
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Lacunary

private def upper (b : ℕ → ℝ) (A r : ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then A * b i * r ^ (j-i) else 0

private lemma row_bound {A r : ℝ} (hA : 0 < A) (hr : 0 ≤ r) (hr' : r < 1)
    (b : ℕ → ℝ) (n i : ℕ) (hb : 0 ≤ b i) :
    ∑ j ∈ Finset.range n, upper b A r i j ≤ A / (1-r) * b i := by
  have he : (Finset.range n).filter (i ≤ ·) = Finset.Ico i n := by
    ext j
    simp [and_comm]
  unfold upper
  rw [← Finset.sum_filter,he,Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left, ← Finset.mul_sum]
  rw [geom_sum_eq hr'.ne, show A / (1-r) * b i = A*b i * (1/(1-r)) by ring]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA.le hb)
  rw [show (r ^ (n-i) - 1) / (r-1) = (1-r ^ (n-i))/(1-r) by
    rw [← neg_div_neg_eq]; ring_nf]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr _)) (sub_nonneg.mpr hr'.le)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- A variable lower mass per window is allowed. Only the earlier window's
mass is charged in a pair estimate. No independence is assumed. -/
theorem overlapping_windows (n : ℕ) (E : ℕ → Set Ω) (b : ℕ → ℝ)
    {A r : ℝ} (hA : 0 < A) (hr : 0 ≤ r) (hr' : r < 1)
    (hm : ∀ i < n, MeasurableSet (E i))
    (hb : ∀ i < n, 0 ≤ b i) (hl : ∀ i < n, b i ≤ μ.real (E i))
    (hp : ∀ i j, i ≤ j → j < n → μ.real (E i ∩ E j) ≤ A * b i * r ^ (j-i)) :
    ∑ i ∈ Finset.range n, b i ≤ 2 * (A / (1-r)) * μ.real (⋃ i ∈ Finset.range n, E i) := by
  let S := Finset.range n
  let G := ⋃ i ∈ S, E i
  let R := 2 * (A / (1-r))
  have hR : 0 < R := by unfold R; have := sub_pos.mpr hr'; positivity
  have hm' : ∀ i ∈ S, MeasurableSet (E i) := fun i hi => hm i (Finset.mem_range.mp hi)
  have hG : MeasurableSet G := S.measurableSet_biUnion hm'
  have hu : ∑ i ∈ S, ∑ j ∈ S, upper b A r i j ≤ A / (1-r) * ∑ i ∈ S, b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => row_bound hA hr hr' b n i (hb i (Finset.mem_range.mp hi))
  have hupper : ∑ i ∈ S, ∑ j ∈ S, μ.real (E i ∩ E j) ≤ R * ∑ i ∈ S, b i := by
    have hc : ∀ i ∈ S, ∀ j ∈ S, μ.real (E i ∩ E j) ≤
        upper b A r i j + upper b A r j i := by
      intro i hi j hj
      have hn (a : ℕ) (ha : a ∈ S) (d : ℕ) : 0 ≤ upper b A r a d := by
        unfold upper
        split
        · exact mul_nonneg (mul_nonneg hA.le (hb a (Finset.mem_range.mp ha))) (pow_nonneg hr _)
        · exact le_rfl
      rcases le_total i j with hij|hji
      · apply le_add_of_le_of_nonneg _ (hn _ hj _)
        rw [upper, ite_eq_left hij]
        exact hp i j hij (Finset.mem_range.mp hj)
      · rw [inter_comm,add_comm]
        apply le_add_of_le_of_nonneg _ (hn _ hi _)
        rw [upper, ite_eq_left hji]
        exact hp j i hji (Finset.mem_range.mp hi)
    refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hc i hi)).trans ?_
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => upper b A r j i)]
    unfold R
    linarith
  let Y (x : Ω) : ℝ := ∑ i ∈ S, (E i).indicator (1 : Ω → ℝ) x
  let Z (x : Ω) : ℝ := ∑ i ∈ S, ∑ j ∈ S, (E i ∩ E j).indicator (1 : Ω → ℝ) x
  have hi {s : Set Ω} (hs : MeasurableSet s) : Integrable (s.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hs
  have hY : Integrable Y μ := integrable_finsetSum S fun i h => hi (hm' i h)
  have hZ : Integrable Z μ := integrable_finsetSum S fun i h =>
    integrable_finsetSum S fun j h' => hi ((hm' i h).inter (hm' j h'))
  have hEY : ∑ i ∈ S, b i ≤ ∫ x, Y x ∂μ := by
    unfold Y
    rw [integral_finsetSum _ (fun i h => hi (hm' i h))]
    exact Finset.sum_le_sum fun i h =>
      (hl i (Finset.mem_range.mp h)).trans_eq (integral_indicator_one (hm' i h)).symm
  have hEZ : (∫ x, Z x ∂μ) ≤ R * ∑ i ∈ S, b i := by
    unfold Z
    rw [integral_finsetSum S (fun i h =>
      integrable_finsetSum S fun j h' => hi ((hm' i h).inter (hm' j h')))]
    refine le_trans (Finset.sum_le_sum fun i h => ?_) hupper
    rw [integral_finsetSum S (fun j h' => hi ((hm' i h).inter (hm' j h')))]
    exact Finset.sum_le_sum fun j h' => (integral_indicator_one ((hm' i h).inter (hm' j h'))).le
  have hineq : ∀ x, 2 * R * Y x ≤ Z x + R^2 * G.indicator (1 : Ω → ℝ) x := by
    intro x
    have he : Z x = Y x ^ 2 := by
      unfold Z Y
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi' : x ∈ E i <;> by_cases hj' : x ∈ E j <;> simp [indicator, hi', hj']
    rw [he]
    by_cases hx : x ∈ G
    · simp only [indicator_of_mem hx, Pi.one_apply]
      nlinarith [sq_nonneg (Y x - R)]
    · have hy : Y x = 0 := Finset.sum_eq_zero fun i h => indicator_of_notMem
        (fun h' => hx (mem_iUnion₂.mpr ⟨i,h,h'⟩)) _
      simp [hy, indicator_of_notMem hx]
  have h := integral_mono (hY.const_mul (2*R)) (hZ.add ((hi hG).const_mul (R^2))) hineq
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hZ ((hi hG).const_mul (R^2)), integral_const_mul,
    integral_indicator_one hG] at h
  change ∑ i ∈ S, b i ≤ R * μ.real G
  apply le_of_mul_le_mul_left _ hR
  linarith [mul_le_mul_of_nonneg_left hEY hR.le]

end Lacunary
