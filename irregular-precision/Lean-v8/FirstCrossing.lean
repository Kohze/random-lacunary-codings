import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The inequality also covers a zero-variance increment. -/
theorem gaussian_nonnegative_half {Y : Ω → ℝ} {v : NNReal}
    (h : HasLaw Y (gaussianReal 0 v) μ) :
    1/2 ≤ μ.real {ω | 0 ≤ Y ω} := by
  have hn := gaussianReal_neg h
  rw [neg_zero] at hn
  have he : μ.real {ω | 0 ≤ -Y ω} = μ.real {ω | 0 ≤ Y ω} := by
    change μ.real ((-Y) ⁻¹' Set.Ici 0) = μ.real (Y ⁻¹' Set.Ici 0)
    rw [Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable hn.aemeasurable measurableSet_Ici,
      ← Measure.map_apply_of_aemeasurable h.aemeasurable measurableSet_Ici, hn.map_eq, h.map_eq]
  have hu : Set.univ ⊆ {ω | 0 ≤ -Y ω} ∪ {ω | 0 ≤ Y ω} := by
    intro ω _
    exact (le_total (Y ω) 0).imp_left neg_nonneg.mpr
  have hb := (measureReal_mono (μ := μ) hu).trans (measureReal_union_le _ _)
  rw [probReal_univ, he] at hb
  linarith

/-- A first crossing among selected dates depends only on the observed past.
    The chance of a nonnegative remaining increment is at least one half.
    No independence between the crossing events themselves is assumed. -/
theorem first_crossing_bound (s : Finset ℕ) (X : ℕ → Ω → ℝ) (n : ℕ) (z : ℝ)
    (hm : ∀ j, Measurable (X j))
    (hi : ∀ t ∈ s, IndepFun (fun ω (j : Fin (t+1)) => X j.val ω)
      (fun ω => X n ω - X t ω) μ)
    (hp : ∀ t ∈ s, 1/2 ≤ μ.real {ω | 0 ≤ X n ω - X t ω}) :
    μ.real {ω | ∃ t ∈ s, z < X t ω} ≤ 2 * μ.real {ω | z < X n ω} := by
  classical
  let P := fun (t : ℕ) (ω : Ω) (j : Fin (t+1)) => X j.val ω
  let W := fun t : ℕ => {x : Fin (t+1) → ℝ | z < x (Fin.last t)} ∩
    (⋂ j : Fin t, ⋂ _ : j.val ∈ s, {x : Fin (t+1) → ℝ | x j.castSucc ≤ z})
  let A := fun t => P t ⁻¹' W t
  let B := fun t => {ω | 0 ≤ X n ω - X t ω}
  let G := fun t => A t ∩ B t
  have hw (t : ℕ) : MeasurableSet (W t) := by
    apply MeasurableSet.inter
    · exact measurableSet_lt measurable_const (measurable_pi_apply _)
    · exact MeasurableSet.iInter (fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_pi_apply _) measurable_const)
  have hg (t : ℕ) : MeasurableSet (G t) :=
    ((hw t).preimage (Measurable.of_eval fun j => hm j.val)).inter
      (measurableSet_le measurable_const ((hm n).sub (hm t)))
  have ha (t : ℕ) (ω : Ω) :
      ω ∈ A t ↔ z < X t ω ∧ ∀ j ∈ s, j < t → X j ω ≤ z := by
    simp only [A,W,P, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Fin.val_last, Fin.val_castSucc]
    exact and_congr_right' ⟨fun h j hj hlt => h ⟨j,hlt⟩ hj, fun h j hj => h j.val hj j.isLt⟩
  have hcover : {ω | ∃ t ∈ s, z < X t ω} ⊆ ⋃ t ∈ s, A t := by
    intro ω hω
    let R := s.filter (fun t => z < X t ω)
    obtain ⟨t,ht,hz⟩ := hω
    have hr : R.Nonempty := ⟨t, mem_filter.mpr ⟨ht,hz⟩⟩
    have hmin := mem_filter.mp (min'_mem R hr)
    refine Set.mem_iUnion₂.mpr ⟨R.min' hr,hmin.1,(ha _ _).mpr ⟨hmin.2,?_⟩⟩
    intro j hj hj'
    exact le_of_not_gt fun h => hj'.not_ge (min'_le R j (mem_filter.mpr ⟨hj,h⟩))
  have hd : (s : Set ℕ).PairwiseDisjoint G := by
    intro i hi' j hj hij
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    have h₁' := (ha i ω).mp h₁.1
    have h₂' := (ha j ω).mp h₂.1
    rcases lt_or_gt_of_ne hij with h|h
    · exact h₁'.1.not_ge (h₂'.2 i hi' h)
    · exact h₂'.1.not_ge (h₁'.2 j hj h)
  have hsub : (⋃ t ∈ s, G t) ⊆ {ω | z < X n ω} := by
    intro ω hω
    obtain ⟨t,_,ht⟩ := Set.mem_iUnion₂.mp hω
    exact lt_of_lt_of_le ((ha t ω).mp ht.1).1 (sub_nonneg.mp ht.2)
  have hhalf (t : ℕ) (ht : t ∈ s) : μ.real (A t) ≤ 2 * μ.real (G t) := by
    have he : μ.real (G t) = μ.real (A t) * μ.real (B t) := by
      have hi' := (hi t ht).measure_inter_preimage_eq_mul (W t) (Set.Ici 0)
        (hw t) measurableSet_Ici
      exact (congrArg ENNReal.toReal hi').trans ENNReal.toReal_mul
    rw [he]
    have hl : 1/2 ≤ μ.real (B t) := hp t ht
    linarith only [mul_le_mul_of_nonneg_left hl (measureReal_nonneg (μ := μ) (s := A t))]
  refine (measureReal_mono hcover (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum hhalf).trans ?_
  rw [← mul_sum, ← measureReal_biUnion_finset hd (fun t _ => hg t)]
  exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by norm_num)

end Irregular
