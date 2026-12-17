import PrecisionTest
import Mathlib.Order.SuccPred.IntervalSucc

open MeasureTheory Set Real
noncomputable section
namespace Lacunary

private lemma rate_integrable_cell {a u v : ℝ} (ha : 1 < a) {B : ℝ → ℝ}
    (hB : ContinuousOn B (Ici a)) (hu : a ≤ u) :
    IntegrableOn (rate B) (Ioc u v) := by
  have hc : ContinuousOn (rate B) (Ici a) := by
    unfold rate
    exact (continuousOn_id.log (fun x hx => (lt_of_lt_of_le (zero_lt_one.trans ha) hx).ne')).mul
      hB.neg.rexp
  exact ((hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu))).integrableOn_Icc).mono_set
    Ioc_subset_Icc_self

/-- Splitting the precision integral into fixed-width epochs preserves convergence.
The boundary need only be continuous on the tail under consideration. -/
theorem epoch_integral_iff {a h : ℝ} (ha : 1 < a) (hh : 0 < h) {B : ℝ → ℝ}
    (hB : ContinuousOn B (Ici a)) :
    IntegrableOn (rate B) (Ioi a) ↔
      Summable (fun i : ℕ => ∫ x in Ioc (a + i * h) (a + (i + 1 : ℝ) * h), rate B x) := by
  let t (i : ℕ) := a + i * h
  let s (i : ℕ) := Ioc (t i) (t (Order.succ i))
  have ht : Monotone t := fun _ _ hij =>
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh.le) _
  have ht0 (i : ℕ) : a ≤ t i := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
  have hu : ¬ BddAbove (range t) := by
    refine not_bddAbove_iff.mpr fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((x - a) / h)
    exact ⟨t n, mem_range_self n, by unfold t; linarith [(div_lt_iff₀ hh).mp hn]⟩
  have hc : (⋃ i, s i) = Ioi a := by
    have he := iUnion_Ioc_map_succ_eq_Ioi (fun i => ht (bot_le : ⊥ ≤ i)) hu
    rwa [show t ⊥ = a by simp [t]] at he
  suffices IntegrableOn (rate B) (⋃ i, s i) ↔
      Summable (fun i : ℕ => ∫ x in s i, rate B x) by
    rw [hc] at this
    simpa [s, t] using this
  constructor
  · intro hi
    exact (hasSum_integral_iUnion (s := s) (fun _ => measurableSet_Ioc)
      ht.pairwise_disjoint_on_Ioc_succ hi).summable
  · intro hs
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun i => rate_integrable_cell ha hB (ht0 i)) (hs.congr fun i => ?_)
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hp := log_pos (ha.trans ((ht0 i).trans_lt hx.1))
    exact (Real.norm_of_nonneg (mul_pos hp (exp_pos (-B x))).le).symm

private lemma grid_cell_bounds {a u v y c C K : ℝ} (ha : 1 < a) (hc : 0 < c)
    {B : ℝ → ℝ} (hB : ContinuousOn B (Ici a)) (hu : a ≤ u) (hv : u < v)
    (hcell : ∀ x ∈ Ioc u v, c ≤ (v - u) * log x ∧ (v - u) * log x ≤ C ∧
      |B x - B y| ≤ K) :
    c * exp (-K) * exp (-B y) ≤ (∫ x in Ioc u v, rate B x) ∧
    (∫ x in Ioc u v, rate B x) ≤ C * exp K * exp (-B y) := by
  have hd := sub_pos.mpr hv
  have hm (r : ℝ) : (∫ _ in Ioc u v, r / (v - u)) = r := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hv.le, smul_eq_mul,
      mul_div_cancel₀ _ hd.ne']
  have hi := rate_integrable_cell ha hB hu (v := v)
  have hcst (r : ℝ) : IntegrableOn (fun _ => r / (v - u)) (Ioc u v) :=
    integrableOn_const measure_Ioc_lt_top.ne
  constructor
  · rw [← hm (c * exp (-K) * exp (-B y))]
    refine setIntegral_mono_on (hcst _) hi measurableSet_Ioc fun x hx => ?_
    obtain ⟨hl, _, he⟩ := hcell x hx
    rw [div_le_iff₀ hd, mul_comm (rate B x), rate, ← mul_assoc, mul_assoc c, ← exp_add]
    exact mul_le_mul hl (exp_le_exp.mpr (by linarith [(abs_le.mp he).2]))
      (exp_pos _).le (hc.le.trans hl)
  · rw [← hm (C * exp K * exp (-B y))]
    refine setIntegral_mono_on hi (hcst _) measurableSet_Ioc fun x hx => ?_
    obtain ⟨hl, hr, he⟩ := hcell x hx
    rw [le_div_iff₀ hd, mul_comm (rate B x), rate, ← mul_assoc, mul_assoc C, ← exp_add]
    exact mul_le_mul hr (exp_le_exp.mpr (by linarith [(abs_le.mp he).1]))
      (exp_pos _).le (hc.le.trans (hl.trans hr))

/-- A sampled version of the epoch test. The subdivision can vary with the epoch.
Each cell has width comparable to the reciprocal logarithm and bounded boundary
oscillation relative to its sample point. This allows rounded sample locations. -/
theorem epoch_grid_iff {a h c C K : ℝ} (ha : 1 < a) (hh : 0 < h) (hc : 0 < c)
    {B : ℝ → ℝ} (hB : ContinuousOn B (Ici a)) (m : ℕ → ℕ) (t y : ℕ → ℕ → ℝ)
    (hstart : ∀ i : ℕ, t i 0 = a + i * h)
    (hend : ∀ i : ℕ, t i (m i) = a + (i + 1 : ℝ) * h)
    (hstep : ∀ i j, j < m i → t i j < t i (j + 1))
    (hcell : ∀ i j, j < m i → ∀ x ∈ Ioc (t i j) (t i (j + 1)),
      c ≤ (t i (j + 1) - t i j) * log x ∧ (t i (j + 1) - t i j) * log x ≤ C ∧
      |B x - B (y i j)| ≤ K) :
    IntegrableOn (rate B) (Ioi a) ↔
      Summable (fun i => ∑ j ∈ Finset.range (m i), exp (-B (y i j))) := by
  let R (i : ℕ) := ∫ x in Ioc (a + i * h) (a + (i + 1 : ℝ) * h), rate B x
  let W (i : ℕ) := ∑ j ∈ Finset.range (m i), exp (-B (y i j))
  have bound (i : ℕ) : c * exp (-K) * W i ≤ R i ∧ R i ≤ C * exp K * W i := by
    have ht (j : ℕ) (hj : j ≤ m i) : t i 0 ≤ t i j := by
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact (ih (Nat.le_of_succ_le hj)).trans (hstep i j hj).le
    have hu (j : ℕ) (hj : j < m i) : a ≤ t i j := by
      refine le_trans ?_ (ht j hj.le)
      rw [hstart]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
    have hint (j : ℕ) (hj : j < m i) :
        IntervalIntegrable (rate B) volume (t i j) (t i (j + 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hstep i j hj).le).mpr
        (rate_integrable_cell ha hB (hu j hj))
    have hb (j : ℕ) (hj : j < m i) := grid_cell_bounds ha hc hB (hu j hj)
      (hstep i j hj) (hcell i j hj)
    unfold R W
    rw [← hstart, ← hend, ← intervalIntegral.integral_of_le (ht _ le_rfl),
      ← intervalIntegral.sum_integral_adjacent_intervals hint, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [intervalIntegral.integral_of_le (hstep i j hj').le]
      exact (hb j hj').1
    · refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [intervalIntegral.integral_of_le (hstep i j hj').le]
      exact (hb j hj').2
  have hw (i : ℕ) : 0 ≤ c * exp (-K) * W i :=
    mul_nonneg (mul_pos hc (exp_pos _)).le (Finset.sum_nonneg fun _ _ => (exp_pos _).le)
  rw [epoch_integral_iff ha hh hB]
  constructor
  · intro hs
    exact (summable_mul_left_iff (mul_pos hc (exp_pos (-K))).ne').mp
      (Summable.of_nonneg_of_le hw (fun i => (bound i).1) hs)
  · intro hs
    exact Summable.of_nonneg_of_le (fun i => (hw i).trans (bound i).1)
      (fun i => (bound i).2) (hs.mul_left (C * exp K))

end Lacunary
