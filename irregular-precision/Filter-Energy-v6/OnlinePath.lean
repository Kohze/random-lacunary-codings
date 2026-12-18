import CompleteClass
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A : Type*} [MeasurableSpace A] {s n : ℕ} {hsn : s ≤ n} {r : ℤ}

namespace ClassPath

variable (p : ClassPath A hsn r)

def level (j : ℕ) := spread p.K (p.online j) p.z
def readWord (x : ℕ → A) : ClassPath A hsn r := {p with x := x}

theorem online_past {j : ℕ} (x : ℕ → A) (y : A) :
    (p.readWord (Function.update x (j+1) y)).online j = (p.readWord x).online j := by
  ext u
  have ht (k : ℕ) (hk : k ≤ j) :
      through p.L s k (u,Function.update x (j+1) y) = through p.L s k (u,x) := by
    unfold through testLikelihood
    apply prod_congr rfl
    intro i hi
    have hne : i ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le ((mem_Icc.mp hi).2.trans hk))
    simp only [Function.update_of_ne hne]
  have he : (u,Function.update x (j+1) y) ∈ survived p.L s j (prefixCap p.V p.G p.B r) ↔
      (u,x) ∈ survived p.L s j (prefixCap p.V p.G p.B r) := by
    unfold survived
    simp only [Set.mem_ofPred_eq]
    apply forall_congr'
    intro k
    apply forall_congr'
    intro hk
    rw [ht k (mem_Icc.mp hk).2]
  by_cases h : (u,x) ∈ survived p.L s j (prefixCap p.V p.G p.B r)
  · simp only [online,readWord,cutDensity,Set.indicator_of_mem (he.mpr h),Set.indicator_of_mem h,ht j le_rfl]
  simp only [online,readWord,cutDensity,Set.indicator_of_notMem (mt he.mp h),Set.indicator_of_notMem h]

theorem online_pos {j : ℕ} (hj : j ≤ n) (u : ℝ) : 0 ≤ p.online j u :=
  cut_nonneg _ _ _ p.hf (fun v i hi => fun y =>
    (p.hn v i (Icc_subset_Icc le_rfl hj hi) y).1) _

theorem online_int {j : ℕ} (hj : j ∈ Icc s n) :
    Integrable (fun u => p.K (p.z-u)*p.online j u) :=
  cut_spread_int (mem_Icc.mp hj).1 p.hf p.hfm p.hl
    (fun u i hi y => (p.hn u i (Icc_subset_Icc le_rfl (mem_Icc.mp hj).2 hi) y).1)
    p.hk p.hkm _ _ _ (spread_int p.z p.hkm p.hk₂ p.hfm p.hf₂)

theorem output_level : 0 ≤ p.output ∧ p.output ≤ p.level n := by
  let Y := classOutput p.f p.L s n p.V p.B p.E p.x
  have hp (u : ℝ) (i : ℕ) (hi : i ∈ Icc s n) (y : A) : 0 ≤ p.L u i y := (p.hn u i hi y).1
  have hh := p.online_int (mem_Icc.mpr ⟨hsn,le_rfl⟩)
  have hY (u : ℝ) : 0 ≤ Y u ∧ Y u ≤ p.online n u := by
    refine ⟨?_,cut_final_class hsn p.V p.G p.B r p.hf hp p.hE (u,p.x)⟩
    exact Set.indicator_nonneg (fun w _ => cut_nonneg s n _ p.hf hp w) _
  have hy : Measurable Y :=
    ((cut_measurable p.hfm p.hl s n (budgetCap p.V p.B)).indicator p.hme).comp measurable_prodMk_right
  have hi : Integrable (fun u => p.K (p.z-u)*Y u) := by
    refine hh.mono' (((p.hkm.comp (measurable_const.sub measurable_id)).mul hy).aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (p.hk _) (hY u).1)]
    exact mul_le_mul_of_nonneg_left (hY u).2 (p.hk _)
  exact ⟨integral_nonneg fun u => mul_nonneg (p.hk _) (hY u).1,
    integral_mono hi hh fun u => mul_le_mul_of_nonneg_left (hY u).2 (p.hk _)⟩

theorem level_update {j : ℕ} (hj : j ∈ Ico s n) :
    0 ≤ p.level (j+1) ∧ p.level (j+1) ≤ p.level j + p.delta j := by
  obtain ⟨hsj,hjn⟩ := mem_Ico.mp hj
  have ha := p.online_int (mem_Icc.mpr ⟨hsj,hjn.le⟩)
  have hb := p.online_int (j:=j+1) (mem_Icc.mpr ⟨by omega,hjn⟩)
  have hz := spread_change_int (L:=fun u => p.L u (j+1) (p.x (j+1))) (D:=p.D) ha
    ((p.hl _).comp measurable_prodMk_right) (fun u => p.hn u _ (mem_Icc.mpr ⟨by omega,hjn⟩) _)
  refine ⟨integral_nonneg fun u => mul_nonneg (p.hk _) (p.online_pos hjn u),?_⟩
  unfold level spread delta spreadChange
  rw [← integral_add ha hz]
  apply integral_mono hb (ha.add hz)
  intro u
  simp only [Pi.add_apply]
  have hv : p.online (j+1) u ≤ p.online j u * p.L u (j+1) (p.x (j+1)) :=
    cut_update hsj _ p.hf (fun v i hi y =>
      (p.hn v i (Icc_subset_Icc le_rfl hjn hi) y).1) (u,p.x)
  linarith only [mul_le_mul_of_nonneg_left hv (p.hk (p.z-u))]

end ClassPath
end Irregular
