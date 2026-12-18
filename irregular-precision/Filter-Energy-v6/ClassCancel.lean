import OnlinePath
import PrefixCancel
import LetterCancel

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
variable {A : Type*} [MeasurableSpace A] {s n : ℕ} {hsn : s ≤ n} {r : ℤ}

theorem class_cancel (p : ClassPath A hsn r) (q : ℕ → Measure A)
    [∀ i, IsProbabilityMeasure (q i)] {j : ℕ} (hj : j ∈ Ico s n)
    (hm : ∀ u, (∫ y, p.L u (j+1) y ∂q (j+1)) ≤ 1)
    (hi : Integrable (fun x => (p.readWord x).level j * (p.readWord x).delta j)
      (Measure.infinitePi q)) :
    (∫ x, (p.readWord x).level j * (p.readWord x).delta j ∂Measure.infinitePi q) ≤ 0 := by
  apply prefix_cancel q (j+1) hi
  intro x
  obtain ⟨hsj,hjn⟩ := mem_Ico.mp hj
  let F := (p.readWord x).online j
  have hpos (u : ℝ) : 0 ≤ p.K (p.z-u)*F u :=
    mul_nonneg (p.hk _) ((p.readWord x).online_pos hjn.le u)
  have hp : 0 ≤ (p.readWord x).level j := integral_nonneg hpos
  have hc := letter_cancel (q (j+1)) ((p.readWord x).online_int (j:=j)
    (mem_Icc.mpr ⟨hsj,hjn.le⟩)) hpos (fun u => p.L u (j+1)) (p.hl _)
    (D:=p.D) (fun u => p.hn u _ (mem_Icc.mpr ⟨by omega,hjn⟩)) hm
  have he (y : A) :
      (p.readWord (Function.update x (j+1) y)).level j *
        (p.readWord (Function.update x (j+1) y)).delta j =
      (p.readWord x).level j * spreadChange p.K F (fun u => p.L u (j+1) y) p.z := by
    unfold ClassPath.level ClassPath.delta
    rw [p.online_past]
    simp only [F,ClassPath.readWord,Function.update_self]
  simp only [he,integral_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hp hc.2

end Irregular
