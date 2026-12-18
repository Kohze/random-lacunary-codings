import ObservableSuffix
import SeedOpening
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

open Filter
open scoped Topology

/-- For each restart it suffices to identify the uncut projected suffix law.
    There is no assumption on the retained event law or on a filter recursion. -/
theorem chain_absolute_continuity (ν : Measure B) [IsProbabilityMeasure ν]
    (Q : Kernel B (Letters A)) [IsMarkovKernel Q]
    (hq : ∀ᵐ z ∂(ν ⊗ₘ Q), z.2 ∈ legal q)
    (D : ℕ → FilterChain p q κ) (R : ∀ m, Reports (D m) τ)
    (b : ∀ m, Budget (D m) ι C) (a : ∀ m, (D m).Seed)
    (hc : ∀ m, (D m).Calibrated)
    (f : Scales → B) (hf : MeasurePreserving f (Measure.infinitePi p) ν)
    (hr : ∀ m, (R m).Side f)
    (hs : Tendsto (fun m => (D m).s 0) atTop atTop)
    (hstart : Tendsto (fun m => ∫ w, |(D m).opening w| ∂recordLaw p q) atTop (𝓝 0))
    (hloss : Tendsto (fun m => ((b m).experiment (a m) (hc m)).real (D m).everRejected)
      atTop (𝓝 0))
    (hlaw : ∀ᶠ m in atTop,
      (ν ⊗ₘ Q).map (sideDrop ((D m).s 0)) =
        ((b m).experiment (a m) (hc m)).map (sideDrop ((D m).s 0) ∘ projected f)) :
    (ν ⊗ₘ Q) ≪ ν.prod (Measure.infinitePi q) ∧
    ∀ᵐ v ∂ν, Q v ≪ Measure.infinitePi q ∧
      ∀ E, InCompletedTail (Q v) E → Q v E = 0 ∨ Q v Eᶜ = 0 := by
  have hC : 0 ≤ C := le_trans (by positivity) (b 0).hC
  let δ := fun m => (b m).error (a m) (hc m)
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_add,δ,Budget.error,Function.comp_apply] using ((hloss.add hstart).add ((innovation_tail hC).comp hs))
  have he : Tendsto (fun m => ENNReal.ofReal (δ m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hd
  suffices h : (ν ⊗ₘ Q) ≪ ν.prod (Measure.infinitePi q) from ⟨h,conditional_tail ν q Q h⟩
  apply joint_suffix_ac ν q _ hq (fun m => (D m).s 0) _ he
  filter_upwards [hlaw] with m hm E hE
  rw [hm]
  exact (R m).suffix_bound (b m) (a m) (hc m) (a m).opening_int ν f hf (hr m) E hE

end FilterChain
end Irregular
