import Cells
import GaussShift

open MeasureTheory ProbabilityTheory Set Filter Real
noncomputable section

namespace Irregular

/-- Translate the interval (x,y] to the adjacent interval of identical
length. On that interval the Gaussian likelihood ratio costs at most
exp(2D) when the difference of squared endpoints is at most D. -/
theorem normal_interval_cost {x y D : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hd : y^2-x^2 ≤ D) :
    (gaussianReal 0 1).real (Ioc x y) ≤ exp (2*D) * normalTail y := by
  let d := y-x
  have d0 : 0 ≤ d := sub_nonneg.mpr hxy
  have hm := gaussianReal_map_add_const (μ := 0) (v := 1) d
  rw [zero_add] at hm
  have hs : Ioc x y = (fun t => t + d) ⁻¹' Ioc y (y+d) := by
    ext t
    simp only [mem_preimage, mem_Ioc, add_le_add_iff_right]
    unfold d
    constructor <;> intro h <;> exact ⟨by linarith,h.2⟩
  have hshift : (gaussianReal 0 1).real (Ioc x y) =
      ∫ t in Ioc y (y+d), gaussianPDFReal d 1 t := by
    rw [Measure.real, hs, ← Measure.map_apply (measurable_id'.add_const d)
      measurableSet_Ioc, hm, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
    exact integral_nonneg (gaussianPDFReal_nonneg _ _)
  have hdens : ∀ t ∈ Ioc y (y+d), gaussianPDFReal d 1 t ≤
      exp (2*D) * gaussianPDFReal 0 1 t := by
    intro t ht
    have h1 := mul_le_mul_of_nonneg_right ht.2 d0
    have h2 : d ≤ y := by unfold d; linarith
    have h3 : y*d ≤ D := by unfold d; nlinarith [mul_le_mul_of_nonneg_left hxy hx]
    have h4 : d*d ≤ y*d := mul_le_mul_of_nonneg_right h2 d0
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    rw [mul_left_comm (exp (2*D)), ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)
  have hpost : (∫ t in Ioc y (y+d), gaussianPDFReal 0 1 t) ≤ normalTail y := by
    have hm' : (gaussianReal 0 1).real (Ioc y (y+d)) ≤ normalTail y :=
      measureReal_mono (fun _ h => h.1)
    rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))] at hm'
    exact hm'
  have hi : IntegrableOn (gaussianPDFReal 0 1) (Ioc y (y+d)) volume :=
    (integrable_gaussianPDFReal _ _).restrict
  rw [hshift]
  refine (setIntegral_mono_on (integrable_gaussianPDFReal _ _).restrict
    (hi.const_mul _) measurableSet_Ioc hdens).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hpost (exp_pos _).le

theorem normal_cell_weight {D h k : ℤ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hd : |k-h| ≤ D) :
    normalTail (√(k : ℝ)) ≤ (exp (2*(D : ℝ))+1) * normalTail (√(h : ℝ)) := by
  have hn := normalTail_nonneg (√(h : ℝ))
  have hx : 0 ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
  have hy : 0 ≤ (h : ℝ) := by exact_mod_cast (by omega : 0 ≤ h)
  rw [add_mul, one_mul]
  rcases le_total (√(k : ℝ)) (√(h : ℝ)) with hxy | hxy
  · have hsq : (√(h : ℝ))^2 - (√(k : ℝ))^2 ≤ (D : ℝ) := by
      rw [Real.sq_sqrt hy,Real.sq_sqrt hx]
      exact_mod_cast (by rw [abs_le] at hd; omega : h-k ≤ D)
    have hcost := normal_interval_cost (sqrt_nonneg _) hxy hsq
    unfold normalTail
    rw [← Ioc_union_Ioi_eq_Ioi hxy]
    exact (measureReal_union_le _ _).trans (add_le_add hcost le_rfl)
  · exact le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le hn)
      (normalTail_antitone hxy)

theorem cell_height_product (z v : ℝ) :
    |(max v 0)^2 - (max z 0)^2| ≤ |v-z| * (|v|+|z|) := by
  rw [sq_sub_sq, mul_comm, abs_mul]
  have hp (x : ℝ) : max x 0 ≤ |x| := max_le (le_abs_self _) (abs_nonneg _)
  have hs : 0 ≤ max v 0 + max z 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  rw [abs_of_nonneg hs]
  exact mul_le_mul (abs_max_sub_max_le_abs _ _ _) (add_le_add (hp v) (hp z)) hs (abs_nonneg _)

/-- The Gaussian weighted series of occupied cells for log times x. -/
def gaussianCells {ι : Type*} (s : Finset ι) (z x : ι → ℝ) : ℝ :=
  cellMass (fun h => normalTail (√(h : ℝ))) s z x

theorem gaussian_cells_iff {ι : Type*} (s : ℕ → Finset ι) (z x v y : ℕ → ι → ℝ)
    {D : ℤ} (hD : 0 ≤ D) (a : ℕ → ℝ)
    (hh : ∀ᶠ i in atTop, ∀ t ∈ s i,
      |(max (v i t) 0)^2 - (max (z i t) 0)^2| ≤ (D : ℝ) ∧
      (cellLevel (v i t) : ℝ) * |y i t-x i t-a i| ≤ (D : ℝ) ∧
      (cellLevel (z i t) : ℝ) * |y i t-x i t-a i| ≤ (D : ℝ)) :
    Summable (fun i => gaussianCells (s i) (v i) (y i)) ↔
    Summable (fun i => gaussianCells (s i) (z i) (x i)) :=
  occupied_series_iff s z x v y (fun h => normalTail (√(h : ℝ)))
    (fun _ => normalTail_nonneg _) hD (C := exp (2*(D : ℝ))+1)
    (fun _ _ hh' hk hd => normal_cell_weight hh' hk hd) a hh


/-- Standardized barrier for observed count n at time t. The parameter
A is the deterministic reset term and θ the nominal density. -/
def clockBarrier (I σ θ A : ℝ) (t n : ℕ) : ℝ :=
  (A - I*((n : ℝ) - θ*t)) / (σ*√(t : ℝ))

/-- A count change bounded by C sqrt(t)/r and the upper envelope C*r
on the two standardized barriers suffice for a constant height error. -/
theorem clock_barrier_distortion {I σ θ A C r : ℝ} {t n m : ℕ}
    (ht : 0 < t) (hs : 0 < σ) (hi : 0 ≤ I) (hr : 0 < r) (hc : 0 ≤ C)
    (hcount : |(m : ℝ) - n| ≤ C * √(t : ℝ) / r)
    (hb : |clockBarrier I σ θ A t m| + |clockBarrier I σ θ A t n| ≤ C*r) :
    |(max (clockBarrier I σ θ A t m) 0)^2 - (max (clockBarrier I σ θ A t n) 0)^2| ≤
      I*C^2/σ := by
  have hp : 0 < √(t : ℝ) := by positivity
  have he : clockBarrier I σ θ A t m - clockBarrier I σ θ A t n =
      -(I * ((m : ℝ)-n)) / (σ * √(t : ℝ)) := by
    unfold clockBarrier
    rw [← sub_div]
    ring
  refine (cell_height_product _ _).trans ?_
  rw [he, abs_div, abs_neg, abs_mul, abs_of_nonneg hi, abs_of_pos (mul_pos hs hp)]
  calc
    _ ≤ I * (C * √(t : ℝ) / r) / (σ*√(t : ℝ)) * (C*r) :=
      mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcount hi)
        (mul_pos hs hp).le) hb (by positivity) (by positivity)
    _ = I*C^2/σ := by field_simp

/-- Stability of the actual Gaussian occupancy series on the same
candidate times. The scale r can vary with both block and time. -/
theorem gaussian_counts_iff (s : ℕ → Finset ℕ) (n m : ℕ → ℕ) (r : ℕ → ℕ → ℝ)
    (A : ℕ → ℝ) {I σ θ C : ℝ} (hs : 0 < σ) (hi : 0 ≤ I) (hc : 0 ≤ C)
    (h : ∀ᶠ i in atTop, ∀ t ∈ s i, 0 < t ∧ 0 < r i t ∧
       |(m t : ℝ) - n t| ≤ C * √(t : ℝ) / r i t ∧
       |clockBarrier I σ θ (A i) t (m t)| +
       |clockBarrier I σ θ (A i) t (n t)| ≤ C * r i t) :
    Summable (fun i => gaussianCells (s i)
      (fun t => clockBarrier I σ θ (A i) t (m t)) (fun t => log (t : ℝ))) ↔
    Summable (fun i => gaussianCells (s i)
      (fun t => clockBarrier I σ θ (A i) t (n t)) (fun t => log (t : ℝ))) := by
  obtain ⟨D, hd⟩ := exists_nat_ge (I*C^2/σ)
  have hD : 0 ≤ (D : ℤ) := by positivity
  refine gaussian_cells_iff s _ _ _ _ hD (fun _ => 0) ?_
  filter_upwards [h] with i he
  intro t ht
  obtain ⟨ht',hr,hcnt,hb⟩ := he t ht
  have hsq := clock_barrier_distortion ht' hs hi hr hc hcnt hb
  refine ⟨hsq.trans ?_, ?_, ?_⟩
  · exact_mod_cast hd
  · simp
  · simp


private lemma barrier_envelope {I σ θ A C r : ℝ} {t m : ℕ}
    (ht : 0 < t) (hs : 0 < σ) (hi : 0 ≤ I)
    (ha : |A| ≤ C * √(t : ℝ) * r)
    (hm : |(m : ℝ) - θ*t| ≤ C * √(t : ℝ) * r) :
    |clockBarrier I σ θ A t m| ≤ (1+I)*C/σ*r := by
  have hp : 0 < √(t : ℝ) := by positivity
  unfold clockBarrier
  rw [abs_div, abs_of_pos (mul_pos hs hp), div_le_iff₀ (mul_pos hs hp)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hi]
  refine (add_le_add ha (mul_le_mul_of_nonneg_left hm hi)).trans_eq ?_
  field_simp

/-- Explicit Theorem 10 scale. Assumptions are pointwise upper bounds for
the reset term, both count residuals and their discrepancy on each late
window. The reset term in the paper is (χ-γ)sᵢ. -/
theorem critical_clock_stability (s : ℕ → Finset ℕ) (n m : ℕ → ℕ)
    (A : ℕ → ℝ) {I σ θ C : ℝ} (hs : 0 < σ) (hi : 0 ≤ I) (hc : 0 ≤ C)
    (h : ∀ᶠ i in atTop, ∀ t ∈ s i,
      let r := √(log (log (log (t : ℝ))))
      0 < t ∧ 0 < r ∧ |A i| ≤ C * √(t : ℝ) * r ∧
      |(m t : ℝ) - θ*t| ≤ C * √(t : ℝ) * r ∧
      |(n t : ℝ) - θ*t| ≤ C * √(t : ℝ) * r ∧
      |(m t : ℝ) - n t| ≤ C * √(t : ℝ) / r) :
    Summable (fun i => gaussianCells (s i)
      (fun t => clockBarrier I σ θ (A i) t (m t)) (fun t => log (t : ℝ))) ↔
    Summable (fun i => gaussianCells (s i)
      (fun t => clockBarrier I σ θ (A i) t (n t)) (fun t => log (t : ℝ))) := by
  let B := (1+I)*C/σ
  have hC : 0 ≤ max C (B+B) := le_max_of_le_left hc
  refine gaussian_counts_iff s n m (fun _ t => √(log (log (log (t : ℝ))))) A hs hi hC ?_
  filter_upwards [h] with i he
  intro t ht
  obtain ⟨ht',hr,ha,hm,hn,hcnt⟩ := he t ht
  refine ⟨ht',hr,hcnt.trans ?_,?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)) hr.le
  · have hb := add_le_add (barrier_envelope ht' hs hi ha hm) (barrier_envelope ht' hs hi ha hn)
    rw [← add_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)

end Irregular
