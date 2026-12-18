import LetterTilt
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Irregular

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- On cylinders, the conditional mass is a measurable reference
    integral. The cylinder π-system then gives the whole stream law. -/
theorem channel_measurable [Countable A] [MeasurableSingletonClass A]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]
    (q' : Ω → ℕ → Measure A) [∀ x i, IsProbabilityMeasure (q' x i)]
    (L : Ω → ℕ → A → ℝ)
    (hl : ∀ j, Measurable (fun z : Ω × A => L z.1 j z.2))
    (hn : ∀ x j a, 0 ≤ L x j a)
    (hm : ∀ x j, (∫ a, L x j a ∂q j) = 1)
    (hQ : ∀ x j, q' x j = (q j).withDensity (fun a => ENNReal.ofReal (L x j a))) :
    Measurable (fun x => Measure.infinitePi (q' x)) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C:=fun E _ => Measurable (fun x => Measure.infinitePi (q' x) E))
    (s:=measurableCylinders (fun _ : ℕ => A)) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) (fun E hE => ?_) (fun E he h => ?_)
    (fun u hd hu h => ?_)
  · have he := MeasurableSet.of_mem_measurableCylinders hE
    obtain ⟨J,S,_,heq⟩ := (mem_measurableCylinders E).mp hE
    have hd (y z : Letters A) (h : ∀ j ∈ J, y j = z j) : y ∈ E ↔ z ∈ E := by
      have h' : J.restrict y = J.restrict z := funext fun j => h _ j.property
      rw [heq,mem_cylinder,mem_cylinder,h']
    let H := fun z : Ω × Letters A => ∏ j ∈ J, L z.1 j (z.2 j)
    have hH : Measurable H := Finset.measurable_fun_prod J fun i _ =>
      (hl i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hr : Measurable fun x => (Measure.infinitePi (q' x)).real E := by
      have he' : (fun x => (Measure.infinitePi (q' x)).real E) =
          fun x => ∫ y, (Prod.snd ⁻¹' E).indicator H (x,y) ∂Measure.infinitePi q := by
        funext x
        rw [letter_tilt q (q' x) (L x) (hn x) (hm x) (hQ x) J E he hd,← integral_indicator he]
        rfl
      rw [he']
      exact ((hH.indicator (measurable_snd he)).stronglyMeasurable.integral_prod_right'
        (ν:=Measure.infinitePi q)).measurable
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hr.ennreal_ofReal
  · simpa [measure_compl he (measure_ne_top _ _)] using Measurable.const_sub h 1
  · simpa [measure_iUnion hd hu] using Measurable.tsum h

def channelKernel (q' : Ω → ℕ → Measure A) [∀ x i, IsProbabilityMeasure (q' x i)]
    (h : Measurable (fun x => Measure.infinitePi (q' x))) : Kernel Ω (Letters A) where
  toFun x := Measure.infinitePi (q' x)
  measurable' := h

instance channelKernel_markov (q' : Ω → ℕ → Measure A) [∀ x i, IsProbabilityMeasure (q' x i)]
    (h : Measurable (fun x => Measure.infinitePi (q' x))) :
    IsMarkovKernel (channelKernel q' h) where
  isProbabilityMeasure x := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (q' x)))

theorem channel_event (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q' : Ω → ℕ → Measure A) [∀ x i, IsProbabilityMeasure (q' x i)]
    (h : Measurable (fun x => Measure.infinitePi (q' x)))
    (E : Set (Ω × Letters A)) (he : MeasurableSet E) :
    (μ ⊗ₘ channelKernel q' h).real E =
      ∫ x, (Measure.infinitePi (q' x)).real {y | (x,y) ∈ E} ∂μ := by
  rw [Measure.real,Measure.compProd_apply he]
  have hm : Measurable (fun x => channelKernel q' h x (Prod.mk x ⁻¹' E)) :=
    Kernel.measurable_kernel_prodMk_left he
  exact (integral_toReal hm.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)).symm

end Irregular
