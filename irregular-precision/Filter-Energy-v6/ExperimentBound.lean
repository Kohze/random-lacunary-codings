import ChainExperiment
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

def everRejected : Set ((Scales × ℝ) × Letters A) :=
  ⋃ i, ⋃ t ∈ Icc (d.s i) (d.n i), (d.jointLive i t)ᶜ

theorem rejected_measurable : MeasurableSet d.everRejected :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
    (d.jointLive_measurable i t).compl

theorem rejected_contains (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i)) :
    (d.jointLive i t)ᶜ ⊆ d.everRejected :=
  Set.subset_iUnion_of_subset i (Set.subset_iUnion_of_subset t
    (Set.subset_iUnion_of_subset ht Set.Subset.rfl))

variable {d} {C : ℝ} {τ : Type*} [Countable A] [MeasurableSingletonClass A]

def Budget.error (b : Budget d ι C) (a : d.Seed) (hc : d.Calibrated) :=
  (b.experiment a hc).real d.everRejected +
    (∫ w, |d.opening w| ∂recordLaw p q) + ∑' j, innovationCost C (d.s 0+j)

theorem Reports.event_bound (R : Reports d τ) (b : Budget d ι C)
    (a : d.Seed) (hc : d.Calibrated) (hi : Integrable d.opening (recordLaw p q))
    (l : ℕ) {E : Set (Record A)} (he : MeasurableSet E)
    (hv : R.Visible (b.i (d.s 0+l)) E) (hd : usesLetters (Icc (d.s 0) (d.s 0+l)) E) :
    (b.experiment a hc).real (eventLift E) ≤ (recordLaw p q).real E + b.error a hc := by
  let t := d.s 0+l
  let i := b.i t
  have ht := b.ht t (Nat.le_add_right _ _)
  have h := R.live_event b a hc i ht he hv hd
  exact d.observable_comparison b hi (b.experiment a hc)
    (fun z => (z.1.1,z.2)) id E (d.jointLive i t) d.everRejected (l+1)
    (d.rejected_contains i ht) h

end FilterChain
end Irregular
