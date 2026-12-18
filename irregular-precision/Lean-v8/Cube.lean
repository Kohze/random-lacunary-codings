import Tensor
import ScalarEnergy
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular

abbrev gaussianAxes (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

def AxisLip {n : ℕ} (f : (Fin n → ℝ) → ℝ) (d : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (x y : Fin n → ℝ), (∀ k, k ≠ i → x k = y k) →
    |f x - f y| ≤ d i * |x i - y i|

/-- One coordinate, without differentiability of the threshold. -/
theorem energy_one_axis (f : ℝ → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hm : Measurable f) (hf : ∀ x y, |f x - f y| ≤ D * |x-y|) :
    energy (gaussianReal 0 1) (fun x => normalTail (f x)) ≤
      D^2 * ∫ x, normalTail (f x) ∂gaussianReal 0 1 := by
  have h := scalar_energy f hd hf
  rw [field_mean_shift _ (field_normal hm)] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h

/-- Multidimensional Gaussian estimate, obtained by actually splitting the
    product measure and summing the squares of the coordinate costs. -/
theorem gaussian_axes_energy {n : ℕ} (f : (Fin n → ℝ) → ℝ) (d : Fin n → ℝ)
    (hm : Measurable f) (hd : ∀ i, 0 ≤ d i) (hl : AxisLip f d) :
    energy (gaussianAxes n) (fun x => normalTail (f x)) ≤
    (∑ i, d i ^ 2) * ∫ x, normalTail (f x) ∂gaussianAxes n := by
  induction n with
  | zero =>
    let z : Fin 0 → ℝ := fun _ => 0
    have eh : (fun x => normalTail (f x)) = fun _ => normalTail (f z) := by
      ext x
      rw [Subsingleton.elim x z]
    rw [eh]
    simp [energy]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have hμ : MeasurePreserving e ((gaussianReal 0 1).prod (gaussianAxes n))
        (gaussianAxes (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0).symm
    have ez (x : ℝ) (y : Fin n → ℝ) : e (x,y) 0 = x :=
      Fin.insertNth_apply_same (α := fun _ => ℝ) 0 x y
    have es (x : ℝ) (y : Fin n → ℝ) (i : Fin n) : e (x,y) i.succ = y i := by
      have h : e (x,y) ((0 : Fin (n+1)).succAbove i) = y i :=
        Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 x y i
      rwa [Fin.zero_succAbove] at h
    let q := fun x => normalTail (f x)
    have he : energy (gaussianAxes (n+1)) q =
        energy ((gaussianReal 0 1).prod (gaussianAxes n)) (fun w => q (e w)) := by
      unfold energy
      rw [hμ.integral_comp' q]
      exact (hμ.integral_comp' (fun x => (q x - ∫ z, q z ∂gaussianAxes (n+1))^2)).symm
    change energy _ q ≤ (∑ i, d i ^ 2) * ∫ x, q x ∂gaussianAxes (n+1)
    rw [he, ← hμ.integral_comp' q, Fin.sum_univ_succ]
    refine energy_tensor (gaussianReal 0 1) (gaussianAxes n)
      ((field_normal hm).comp e.measurable) ?_ ?_
    · intro y
      refine energy_one_axis (fun x => f (e (x,y))) (hd 0)
        (hm.comp (e.measurable.comp (measurable_id.prodMk measurable_const))) ?_
      intro x x'
      have hp := hl 0 (e (x,y)) (e (x',y)) (by
        refine Fin.forall_fin_succ.mpr ⟨by simp,?_⟩
        intro j _
        rw [es,es])
      rwa [ez,ez] at hp
    · intro x
      refine ih (fun y => f (e (x,y))) (fun j => d j.succ)
        (hm.comp (e.measurable.comp (measurable_const.prodMk measurable_id)))
        (fun j => hd j.succ) ?_
      intro i y y' hy
      have hp := hl i.succ (e (x,y)) (e (x,y')) (by
        refine Fin.forall_fin_succ.mpr ⟨fun _ => by rw [ez,ez],?_⟩
        intro j hj
        rw [es,es]
        exact hy j fun h => hj (congrArg Fin.succ h))
      rwa [es,es] at hp

end Irregular
