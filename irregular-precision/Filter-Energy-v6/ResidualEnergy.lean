import ResidualCoeff


open MeasureTheory Real Finset Filter
open scoped Topology
noncomputable section
namespace Irregular

theorem unit_parseval {h : ℝ → ℂ} (hf : MemLp h 2 (volume.restrict (Set.Ioc 0 1))) :
    HasSum (fun i => ‖unitCoeff h i‖ ^ 2) (∫ x in (0:ℝ)..1, ‖h x‖^2) := by
  simpa only [sub_zero,inv_one,one_smul,unitCoeff] using
    hasSum_sq_fourierCoeffOn (show (0:ℝ) < 1 by norm_num) hf

theorem residual_energy (S : Finset ℤ) {h : ℝ → ℂ}
    (hf : MemLp h 2 (volume.restrict (Set.Ioc 0 1))) :
    (∫ x in (0:ℝ)..1, ‖wave S (unitCoeff h) x - h x‖^2) =
      (∫ x in (0:ℝ)..1, ‖h x‖^2) - ∑ i ∈ S, ‖unitCoeff h i‖^2 := by
  let b := fun i => if i ∈ S then ‖unitCoeff h i‖^2 else 0
  have hb : HasSum b (∑ i ∈ S, ‖unitCoeff h i‖^2) := by
    have ht : HasSum b (∑ i ∈ S, b i) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by simp [b,hi]
    rwa [sum_congr (s₂:=S) (g:=fun i => ‖unitCoeff h i‖^2) rfl (fun i hi => by simp [b,hi])] at ht
  have hr := unit_parseval (h:=fun x => wave S (unitCoeff h) x - h x)
    ((wave_L2 S (unitCoeff h)).sub hf)
  have he : (fun i => ‖unitCoeff (fun x => wave S (unitCoeff h) x - h x) i‖^2) =
      (fun i => ‖unitCoeff h i‖^2 - b i) := by
    funext i
    rw [residual_coeff S hf]
    by_cases hi : i ∈ S <;> simp [b,hi]
  rw [he] at hr
  exact hr.unique ((unit_parseval hf).sub hb)

def activeModes (n : ℕ) := (Finset.Icc (-(n:ℤ)) n).erase 0

theorem active_ne (n : ℕ) (i : ℤ) (hi : i ∈ activeModes n) : i ≠ 0 :=
  (mem_erase.mp hi).1

theorem integer_boxes : Tendsto (fun n : ℕ => Finset.Icc (-(n:ℤ)) n) atTop atTop := by
  apply tendsto_atTop.2
  intro S
  refine eventually_atTop.2 ⟨S.sup Int.natAbs,?_⟩
  intro n hn i hi
  have ht := (Finset.le_sup (f:=Int.natAbs) hi).trans hn
  exact mem_Icc.mpr (by omega)

theorem unit_L2_limit {h : ℝ → ℂ} (hf : MemLp h 2 (volume.restrict (Set.Ioc 0 1)))
    (hz : unitCoeff h 0 = 0) :
    Tendsto (fun n => ∫ x in (0:ℝ)..1, ‖wave (activeModes n) (unitCoeff h) x - h x‖^2)
      atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => ∑ i ∈ Finset.Icc (-(n:ℤ)) n, ‖unitCoeff h i‖^2)
      atTop (𝓝 (∫ x in (0:ℝ)..1, ‖h x‖^2)) :=
    (unit_parseval hf).comp integer_boxes
  have he (n : ℕ) : (∑ i ∈ activeModes n, ‖unitCoeff h i‖^2) =
      ∑ i ∈ Finset.Icc (-(n:ℤ)) n, ‖unitCoeff h i‖^2 := by
    simp [activeModes,hz]
  simp only [residual_energy _ hf,he]
  let E : ℝ := ∫ x in (0:ℝ)..1, ‖h x‖^2
  have ht : Tendsto (fun n : ℕ => E - ∑ i ∈ Finset.Icc (-(n:ℤ)) n, ‖unitCoeff h i‖^2)
      atTop (𝓝 (E-E)) := tendsto_const_nhds.sub hs
  rw [sub_self] at ht
  exact ht

end Irregular
