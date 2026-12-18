import ChainSignal
import RetainedIdentity
import LiveMeasurable
import LivePrefixUse
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

open scoped Classical

structure Seed (d : FilterChain p q κ) where
  g : Scales → ℝ → ℝ
  joint : Measurable (Function.uncurry g)
  nonneg : ∀ x u, 0 ≤ g x u
  mass : ∀ x, (∫ u, g x u) ≤ 1
  unit : ∀ᵐ x ∂Measure.infinitePi p, (∫ u, g x u) = 1
  initial : ∀ x y, d.initial.f x y = g x

variable {d} {C : ℝ} {τ : Type*}

theorem Seed.start_mass (a : d.Seed) : ∀ x y, (∫ u, d.initial.f x y u) ≤ 1 := by
  intro x y
  simp only [a.initial]
  exact a.mass x

def eventLift (E : Set (Record A)) : Set ((Scales × ℝ) × Letters A) :=
  (fun z => (z.1.1,z.2)) ⁻¹' E

theorem eventLift_measurable {E : Set (Record A)} (he : MeasurableSet E) :
    MeasurableSet (eventLift E) :=
  he.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

def usesLetters (J : Finset ℕ) (E : Set (Record A)) :=
  ∀ x y y', (∀ j ∈ J, y j = y' j) → ((x,y) ∈ E ↔ (x,y') ∈ E)

variable [Countable A] [MeasurableSingletonClass A]

theorem Reports.seed_identity (R : Reports d τ) (b : Budget d ι C)
    (a : d.Seed) (hc : d.Calibrated)
    (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i)) {E : Set (Record A)}
    (he : MeasurableSet E) (hv : R.Visible i E) (hd : usesLetters (Icc (d.s 0) t) E) :
    letI := b.letters_prob hc
    (∫ z, (Measure.infinitePi (b.letters z)).real
      {y | (z,y) ∈ eventLift E ∩ d.jointLive i t} ∂seedLaw p a.g) =
      ∫ w in E, d.retained i t w ∂recordLaw p q := by
  let _ := b.letters_prob hc
  let J := Icc (d.s 0) t
  let U := eventLift E ∩ d.jointLive i t
  have hu : MeasurableSet U := (eventLift_measurable he).inter (d.jointLive_measurable i t)
  have hp : ∀ z y y', (∀ j ∈ J, y j = y' j) → ((z,y) ∈ U ↔ (z,y') ∈ U) := by
    intro z y y' h
    exact and_congr (hd z.1 y y' h) (d.jointLive_prefix i ht z y y' h)
  have h := (seed_tilt p q a.g a.joint a.nonneg a.unit b.letters b.signal
    b.signal_measurable b.signal_nonneg (b.signal_mean hc) (fun _ _ => rfl) J U hu hp).2.2.2
  refine h.trans ?_
  rw [R.retained_identity b.hc a.start_mass i ht he hv,← integral_indicator he]
  apply integral_congr_ae
  filter_upwards with w
  simp only [a.initial]
  by_cases hw : w ∈ E
  · rw [Set.indicator_of_mem hw]
    apply integral_congr_ae
    filter_upwards with u
    have heq : ((w.1,u),w.2) ∈ U ↔ d.live i t w u := ⟨And.right,fun h => ⟨hw,h⟩⟩
    by_cases hz : d.live i t w u
    · rw [Set.indicator_of_mem (heq.mpr hz),liveWeight,ite_eq_left hz]
      exact congrArg (a.g w.1 u * ·) (b.signal_product i ht w u)
    rw [Set.indicator_of_notMem (mt heq.mp hz),liveWeight,ite_eq_right hz]
  rw [Set.indicator_of_notMem hw]
  apply integral_eq_zero_of_ae
  filter_upwards with u
  rw [Set.indicator_of_notMem (show ((w.1,u),w.2) ∉ U from fun h => hw h.1),mul_zero,Pi.zero_apply]

end FilterChain
end Irregular
