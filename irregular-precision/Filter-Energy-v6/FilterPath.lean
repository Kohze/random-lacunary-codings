import FilterMeasurable
import TerminalProfile
import SpreadTransition
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A] {s n : ℕ} {R C : ℝ}
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterBlock
variable (d : FilterBlock p q κ s n R C) (F : Incoming A s R) (B : ℝ) (r : ℤ)


def path (x : Scales) (w y : Letters A) (z : ℝ) : ClassPath A d.hsn r where
  f := F.f x w
  K := d.K x
  L := d.L x
  V := d.V x
  G := d.G
  B := B
  D := d.D₀
  E := finalClass (d.L x) d.hsn (d.V x) d.G r
  x := y
  z := z
  hf := F.nonneg x w
  hfm := (F.slice w).comp measurable_prodMk_left
  hf₂ := F.square x w
  hl i := (d.hl i).comp ((measurable_prodMk_left.comp measurable_fst).prodMk measurable_snd)
  hn := d.hn x
  hk := d.hkn x
  hkm := d.hkm.comp measurable_prodMk_left
  hk₂ := d.hk₂ x
  hE := Set.Subset.rfl
  hme := by
    have h : Measurable fun z : ℝ × Letters A => ((x,z.2),z.1) := by fun_prop
    have hs := (terminal_measurable d.hsn r d.G d.hl d.hv).preimage h
    have ee : (fun z : ℝ × Letters A => ((x,z.2),z.1)) ⁻¹'
        {z : (Scales × Letters A) × ℝ |
          (z.2,z.1.2) ∈ finalClass (d.L z.1.1) d.hsn (d.V z.1.1) d.G r} =
        finalClass (d.L x) d.hsn (d.V x) d.G r := by
      ext a
      simp only [Set.mem_preimage,Set.mem_ofPred_eq,Prod.mk.eta]
    rw [ee] at hs
    exact hs

def result (x : Scales) (w y : Letters A) (z : ℝ) := (d.path F B r x w y z).output

theorem result_measurable (w : Letters A → Letters A) (hw : Measurable w) :
    Measurable fun v : (Scales × ℝ) × Letters A => d.result F B r v.1.1 (w v.2) v.2 v.1.2 := by
  let X := (Scales × ℝ) × Letters A
  let J := fun (v : X) u => classOutput (F.f v.1.1 (w v.2)) (d.L v.1.1) s n
    (d.V v.1.1) B (finalClass (d.L v.1.1) d.hsn (d.V v.1.1) d.G r) v.2 u
  have hJ : Measurable (Function.uncurry J) := by
    let P := fun z : X × ℝ => ((z.1.1.1,z.1.2),z.2)
    have hp : Measurable P := by unfold P X; fun_prop
    have hh := (terminal_measurable d.hsn r d.G d.hl d.hv).preimage hp
    have hb (i : ℕ) : Measurable fun x => budgetCap (d.V x) B i :=
      ((d.hv i).sub measurable_const).sub measurable_const
    have h₀ := (class_cut_measurable (f:=fun (_ : Scales) (_ : ℝ) => (1:ℝ)) measurable_const d.hl hb s n).comp hp
    have hf : Measurable fun z : X × ℝ => F.f z.1.1.1 (w z.1.2) z.2 :=
      F.joint.comp (show Measurable (fun z : X × ℝ => ((z.1.1.1,z.2),w z.1.2)) by unfold X; fun_prop)
    have he : Function.uncurry J = (P ⁻¹' {z : (Scales × Letters A) × ℝ |
        (z.2,z.1.2) ∈ finalClass (d.L z.1.1) d.hsn (d.V z.1.1) d.G r}).indicator
        (fun z => F.f z.1.1.1 (w z.1.2) z.2 *
         cutDensity (fun _ => 1) (d.L z.1.1.1) s n (budgetCap (d.V z.1.1.1) B) (z.2,z.1.2)) := by
      funext z
      simp only [Function.uncurry,J,classOutput,Set.indicator,cutDensity,P,Set.mem_preimage,
        Set.mem_ofPred_eq,one_mul,mul_ite,mul_zero]
      classical
      exact if_congr Iff.rfl rfl rfl
    rw [he]
    exact (hf.mul h₀).indicator hh
  exact measurable_spread (K:=fun v : X => d.K v.1.1)
    (d.hkm.comp (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd))
    hJ (measurable_snd.comp measurable_fst)

end FilterBlock
end Irregular
