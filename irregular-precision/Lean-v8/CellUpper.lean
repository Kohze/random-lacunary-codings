import FirstCrossing
import GaussianCells

open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular

private theorem upper_step_cost {h : ℝ} (hh : 1 ≤ h) :
    normalTail (√(h-1)) ≤ (exp 2 + 1) * normalTail (√h) := by
  have ht := sqrt_le_sqrt (show h-1 ≤ h by linarith)
  have hu := normal_interval_cost (sqrt_nonneg _) ht
    (show (√h)^2 - (√(h-1))^2 ≤ 1 by
      rw [sq_sqrt (by linarith), sq_sqrt (by linarith)]; linarith)
  rw [mul_one] at hu
  rw [add_mul, one_mul]
  unfold normalTail
  conv_lhs => rw [← Set.Ioc_union_Ioi_eq_Ioi ht]
  exact (measureReal_union_le _ _).trans (add_le_add hu le_rfl)

private theorem upper_zero_tail : 1/2 ≤ normalTail 0 := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hl : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) := ⟨measurable_id.aemeasurable,Measure.map_id⟩
  rw [normalTail, Measure.real, measure_congr Ioi_ae_eq_Ici]
  exact gaussian_nonnegative_half _ hl

/-- The common log-variance cell implies (h-1)Vₙ ≤ hVₜ by
    log(Vₜ/Vₙ) ≤ Vₜ/Vₙ - 1. The variance need not be monotone. -/
private theorem upper_threshold {c : ℤ × ℤ} {z u v : ℝ}
    (hh : 1 < c.1) (hu : 0 < u) (hv : 0 < v)
    (ht : oneCell z (log u) = c) (hn : ⌊(c.1:ℝ)*log v⌋ = c.2) :
    √((c.1:ℝ)-1) * √v ≤ z * √u := by
  have hl : cellLevel z = c.1 := congrArg Prod.fst ht
  have hx : ⌊(cellLevel z:ℝ)*log u⌋ = c.2 := congrArg Prod.snd ht
  rw [hl] at hx
  have he : ⌊(max z 0)^2⌋ = c.1 := by unfold cellLevel at hl; omega
  have hz : (c.1:ℝ) ≤ (max z 0)^2 := he ▸ Int.floor_le _
  have hh' : 1 < (c.1:ℝ) := by exact_mod_cast hh
  have hz' : 0 ≤ z := by
    by_contra! h
    rw [max_eq_right h.le] at hz
    linarith
  rw [max_eq_left hz'] at hz
  have ha := Int.floor_le ((c.1:ℝ)*log u)
  have hb := Int.lt_floor_add_one ((c.1:ℝ)*log v)
  rw [hx] at ha
  rw [hn] at hb
  have hlog := log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at hlog
  have hratio : (c.1:ℝ)-1 ≤ (c.1:ℝ)*(u/v) := by
    linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (c.1:ℝ) by linarith)]
  rw [← mul_div_assoc, le_div_iff₀ hv] at hratio
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by linarith), sq_sqrt hv.le, sq_sqrt hu.le]
  exact hratio.trans (mul_le_mul_of_nonneg_right hz hu.le)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A single occupied cell costs at most a universal multiple of its
    Gaussian weight, regardless of how many dates the cell contains. -/
theorem cell_upper_probability (s : Finset ℕ) (X : ℕ → Ω → ℝ) (z V : ℕ → ℝ) (c : ℤ × ℤ)
    (hc : ∀ t ∈ s, oneCell (z t) (log (V t)) = c)
    (hv : ∀ t ∈ s, 0 < V t) (hm : ∀ j, Measurable (X j))
    (hl : ∀ t ∈ s, HasLaw (fun ω => X t ω / √(V t)) (gaussianReal 0 1) μ)
    (hi : ∀ t ∈ s, ∀ n ∈ s, t ≤ n → IndepFun (fun ω (j : Fin (t+1)) => X j.val ω)
      (fun ω => X n ω - X t ω) μ)
    (hp : ∀ t ∈ s, ∀ n ∈ s, t ≤ n → 1/2 ≤ μ.real {ω | 0 ≤ X n ω - X t ω}) :
    μ.real {ω | ∃ t ∈ s, z t < X t ω / √(V t)} ≤
      2 * (exp 2 + 1) * normalTail (√(c.1:ℝ)) := by
  by_cases hs : s.Nonempty
  · let n := s.max' hs
    have hn : n ∈ s := max'_mem s hs
    have he : cellLevel (z n) = c.1 := congrArg Prod.fst (hc n hn)
    have hh : 1 ≤ c.1 := he ▸ le_max_left _ _
    have hcost := upper_step_cost (h := (c.1:ℝ)) (by exact_mod_cast hh)
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 2))
    rcases hh.eq_or_lt with h|h
    · rw [← h, Int.cast_one, sub_self, sqrt_zero]
      refine (measureReal_mono (Set.subset_univ _)).trans ?_
      rw [probReal_univ]
      linarith [upper_zero_tail]
    have hcell : ⌊(cellLevel (z n):ℝ)*log (V n)⌋ = c.2 := congrArg Prod.snd (hc n hn)
    rw [he] at hcell
    let a := √((c.1:ℝ)-1)
    have hvn := hv n hn
    have hc' : {ω | ∃ t ∈ s, z t < X t ω / √(V t)} ⊆
        {ω | ∃ t ∈ s, a * √(V n) < X t ω} := by
      rintro ω ⟨t,ht,hx⟩
      exact ⟨t,ht,lt_of_le_of_lt (upper_threshold h (hv t ht) hvn (hc t ht) hcell)
        ((lt_div_iff₀ (sqrt_pos.2 (hv t ht))).mp hx)⟩
    refine (measureReal_mono hc').trans ((first_crossing_bound μ s X n (a * √(V n)) hm
      (fun t ht => hi t ht n hn (le_max' s t ht))
      (fun t ht => hp t ht n hn (le_max' s t ht))).trans_eq ?_)
    have heq : {ω | a * √(V n) < X n ω} =
        (fun ω => X n ω / √(V n)) ⁻¹' Set.Ioi a := by
      ext ω
      exact (lt_div_iff₀ (sqrt_pos.2 hvn)).symm
    rw [heq,Measure.real,← Measure.map_apply_of_aemeasurable (hl n hn).aemeasurable
      measurableSet_Ioi,(hl n hn).map_eq]
    rfl
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp only [notMem_empty, false_and, exists_false, Set.ofPred_false, measureReal_empty]
    exact mul_nonneg (by positivity) (normalTail_nonneg _)

/-- The union bound pays once per occupied cell, even when a cell
    contains many dates or the endpoint increment has zero variance. -/
theorem cells_upper_probability (s : Finset ℕ) (X : ℕ → Ω → ℝ) (z V : ℕ → ℝ)
    (hv : ∀ t ∈ s, 0 < V t) (hm : ∀ j, Measurable (X j))
    (hl : ∀ t ∈ s, HasLaw (fun ω => X t ω / √(V t)) (gaussianReal 0 1) μ)
    (hi : ∀ t ∈ s, ∀ n ∈ s, t ≤ n → IndepFun (fun ω (j : Fin (t+1)) => X j.val ω)
      (fun ω => X n ω - X t ω) μ)
    (hp : ∀ t ∈ s, ∀ n ∈ s, t ≤ n → 1/2 ≤ μ.real {ω | 0 ≤ X n ω - X t ω}) :
    μ.real {ω | ∃ t ∈ s, z t < X t ω / √(V t)} ≤
      2 * (exp 2 + 1) * gaussianCells s z (fun t => log (V t)) := by
  let C := occupiedCells s z (fun t => log (V t))
  let S := fun c => s.filter (fun t => oneCell (z t) (log (V t)) = c)
  let E := fun c => {ω | ∃ t ∈ S c, z t < X t ω / √(V t)}
  have hsub : {ω | ∃ t ∈ s, z t < X t ω / √(V t)} ⊆ ⋃ c ∈ C, E c := by
    rintro ω ⟨t,ht,hx⟩
    exact Set.mem_iUnion₂.mpr ⟨oneCell (z t) (log (V t)), mem_image.mpr ⟨t,ht,rfl⟩,
      t,mem_filter.mpr ⟨ht,rfl⟩,hx⟩
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [gaussianCells, cellMass, mul_sum]
  apply sum_le_sum
  intro c _
  have hs : S c ⊆ s := filter_subset _ _
  exact cell_upper_probability μ (S c) X z V c (fun _ ht => (mem_filter.mp ht).2)
    (fun _ ht => hv _ (hs ht)) hm (fun _ ht => hl _ (hs ht))
    (fun _ ht _ hn => hi _ (hs ht) _ (hs hn)) (fun _ ht _ hn => hp _ (hs ht) _ (hs hn))

end Irregular
