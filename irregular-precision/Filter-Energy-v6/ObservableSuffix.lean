import ExperimentBound
import JointFilter
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)
open ProbabilityTheory
variable {d} {C : ℝ} {τ : Type*} [Countable A] [MeasurableSingletonClass A]
variable {B : Type*} [MeasurableSpace B]

def Reports.Side (R : Reports d τ) (f : Scales → B) : Prop :=
  ∀ j x a b, (R.rep j).readout.g a = (R.rep j).readout.g b →
    f (Function.update x (d.n j+1) a) = f (Function.update x (d.n j+1) b)

def shown (f : Scales → B) (w : Record A) := (f w.1,w.2)
def projected (f : Scales → B) (z : (Scales × ℝ) × Letters A) := (f z.1.1,z.2)

theorem Reports.suffix_bound (R : Reports d τ) (b : Budget d ι C)
    (a : d.Seed) (hc : d.Calibrated) (hi : Integrable d.opening (recordLaw p q))
    (ν : Measure B) [IsProbabilityMeasure ν] (f : Scales → B)
    (hf : MeasurePreserving f (Measure.infinitePi p) ν) (hr : R.Side f)
    (E : Set (B × Letters A)) (he : finiteSideEvent E) :
    ((b.experiment a hc).map (sideDrop (d.s 0) ∘ projected f)) E ≤
      ((ν.prod (Measure.infinitePi q)).map (sideDrop (d.s 0))) E +
        ENNReal.ofReal (b.error a hc) := by
  obtain ⟨hm,l,hl⟩ := he
  let T := sideDrop (A:=A) (B:=B) (d.s 0)
  let U := (T ∘ shown f) ⁻¹' E
  have hp : MeasurePreserving (shown f) (recordLaw p q) (ν.prod (Measure.infinitePi q)) :=
    hf.prod (MeasurePreserving.id _)
  have ht : Measurable T := measurable_sideDrop _
  have hu : MeasurableSet U := hm.preimage (ht.comp hp.measurable)
  have hv : R.Visible (b.i (d.s 0+l)) U := by
    intro j _ w x y h
    simp only [U,Set.mem_preimage,Function.comp_apply,shown,reroll,hr j w.1 x y h]
  have hd : usesLetters (Icc (d.s 0) (d.s 0+l)) U := by
    intro x y y' hy
    exact hl (f x) (dropLetters (d.s 0) y) (dropLetters (d.s 0) y')
      (fun i hi => hy (d.s 0+i) (mem_Icc.mpr ⟨by omega,by omega⟩))
  have h := R.event_bound b a hc hi l hu hv hd
  have hm' : Measurable (projected (A:=A) f) :=
    (hf.measurable.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have heq : (ν.prod (Measure.infinitePi q)) (T ⁻¹' E) = (recordLaw p q) U := by
    rw [← hp.map_eq,Measure.map_apply hp.measurable (hm.preimage ht)]
    rfl
  rw [Measure.map_apply (ht.comp hm') hm,Measure.map_apply ht hm,heq]
  change (b.experiment a hc) (eventLift U) ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top (b.experiment a hc) (eventLift U))]
  exact (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (le_of_eq (ENNReal.ofReal_toReal (measure_ne_top (recordLaw p q) U))) le_rfl))

end FilterChain
end Irregular
