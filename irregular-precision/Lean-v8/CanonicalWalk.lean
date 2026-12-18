import StreamPaths
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Irregular

/-- One canonical law for all clocks, calendars and deterministic drifts. -/
abbrev canonicalWalk : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

def canonicalAxis (k : ℕ) (ω : ℕ → ℝ) := ω k

theorem canonical_measurable (k : ℕ) : Measurable (canonicalAxis k) :=
  measurable_pi_apply k

theorem canonical_independent : iIndepFun canonicalAxis canonicalWalk :=
  iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
    (X := fun _ x => x) (fun _ => measurable_id)

theorem canonical_law (k : ℕ) : HasLaw (canonicalAxis k) (gaussianReal 0 1) canonicalWalk :=
  ⟨(canonical_measurable k).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ => gaussianReal 0 1) k⟩

def canonicalHitProb (P : Calendar) (N : ℕ → ℕ) (I a τ : ℝ) (D : ℕ → ℝ) :=
  canonicalWalk.real {x | 0 < value P.test (walkTrace P N I a τ D x)}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The law holds on the entire sequence space. Thus the same argument
also transports measurable events involving multiple calendar entries. -/
theorem walk_sequence_law (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) :
    HasLaw (fun ω i => X i ω) canonicalWalk μ :=
  hi.hasLaw_infinitePi hl (Measurable.of_eval hm).aemeasurable

theorem walk_score_canonical (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    (P : Calendar) (N : ℕ → ℕ) (I a τ : ℝ) (D : ℕ → ℝ)
    (A : Set ℝ) (hA : MeasurableSet A) :
    μ.real {ω | value P.test (walkTrace P N I a τ D (fun i => X i ω)) ∈ A} =
      canonicalWalk.real {x | value P.test (walkTrace P N I a τ D x) ∈ A} := by
  have h := walk_sequence_law hm hi hl
  unfold Measure.real
  rw [← h.map_eq]
  exact congrArg ENNReal.toReal (Measure.map_apply_of_aemeasurable h.aemeasurable
    (hA.preimage (measurable_walk_value P N I a τ D))).symm

theorem walk_hit_canonical (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    (P : Calendar) (N : ℕ → ℕ) (I a τ : ℝ) (D : ℕ → ℝ) :
    μ.real {ω | 0 < value P.test (walkTrace P N I a τ D (fun i => X i ω))} =
      canonicalHitProb P N I a τ D :=
  walk_score_canonical hm hi hl P N I a τ D (Set.Ioi 0) measurableSet_Ioi

end Irregular
