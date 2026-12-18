import ProductChannel
import SeedIdentity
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

def Budget.channel (b : Budget d ι C) (hc : d.Calibrated) : Kernel (Scales × ℝ) (Letters A) :=
  letI := b.letters_prob hc
  channelKernel b.letters (channel_measurable q b.letters b.signal b.signal_measurable
    b.signal_nonneg (b.signal_mean hc) (fun _ _ => rfl))

instance Budget.channel_markov (b : Budget d ι C) (hc : d.Calibrated) :
    IsMarkovKernel (b.channel hc) := by
  let _ := b.letters_prob hc
  unfold Budget.channel
  infer_instance

def Budget.experiment (b : Budget d ι C) (a : d.Seed) (hc : d.Calibrated) :=
  seedLaw p a.g ⊗ₘ b.channel hc

instance Budget.experiment_prob (b : Budget d ι C) (a : d.Seed) (hc : d.Calibrated) :
    IsProbabilityMeasure (b.experiment a hc) := by
  let _ := seed_probability p a.g a.joint a.nonneg a.unit
  unfold Budget.experiment
  infer_instance

theorem Reports.live_event (R : Reports d τ) (b : Budget d ι C)
    (a : d.Seed) (hc : d.Calibrated)
    (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i)) {E : Set (Record A)}
    (he : MeasurableSet E) (hv : R.Visible i E) (hd : usesLetters (Icc (d.s 0) t) E) :
    (b.experiment a hc).real (eventLift E ∩ d.jointLive i t) =
      ∫ w in E, d.retained i t w ∂recordLaw p q := by
  let _ := seed_probability p a.g a.joint a.nonneg a.unit
  let _ := b.letters_prob hc
  exact (channel_event (seedLaw p a.g) b.letters (channel_measurable q b.letters b.signal
    b.signal_measurable b.signal_nonneg (b.signal_mean hc) (fun _ _ => rfl)) _
    ((eventLift_measurable he).inter (d.jointLive_measurable i t))).trans
      (R.seed_identity b a hc i ht he hv hd)

end FilterChain
end Irregular
