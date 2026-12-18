import StreamPair
import StreamSplit
import ScoreTest

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Irregular

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {μ : Measure Ω}

/-- Produce a covariance input from an independent coordinate decomposition
and path identities. The same sample paths are used for both scores.
The early residuals B₀, S₀ are deterministic drifts. -/
def streamPair_of_paths (Q P : Calendar) (N : ℕ → ℕ) (I a τ σ : ℝ)
    (B S : Ω → ℕ → ℝ) (B₀ S₀ : ℕ → ℝ) (R t₀ w : ℕ)
    (ν : Measure W) [IsProbabilityMeasure ν]
    (u : Ω → ((Fin (2*R) → ℝ) × W) × ℝ)
    (hu : HasLaw u (((gaussianAxes (2*R)).prod ν).prod (gaussianReal 0 1)) μ)
    (B' S' : W → ℕ → ℝ)
    (hb : ∀ t, Measurable fun y => B' y t) (hs : ∀ t, Measurable fun y => S' y t)
    (hN : ∀ t ∈ dates Q, N t ≤ R)
    (hd : ∀ t ∈ dates Q, t ≤ R)
    (hp : ∀ k ∈ P.test.K, ∀ t ∈ (P.test.W k).times, t ≤ t₀-w)
    (ht : ∀ t ∈ P.test.J.times, t₀ ≤ t)
    (hE : ∀ᵐ ω ∂μ,
      (∀ t ≤ R, B ω t = B₀ t + streamPrefix 0 (u ω).1.1 t) ∧
      (∀ t ≤ R, S ω t = S₀ t + τ * streamPrefix 1 (u ω).1.1 t))
    (hL : ∀ᵐ ω ∂μ,
      (∀ t, B ω t = B' (u ω).1.2 t + streamPrefix 0 (u ω).1.1 t) ∧
      (∀ t ≤ t₀-w, S ω t = S' (u ω).1.2 t + τ * streamPrefix 1 (u ω).1.1 t) ∧
      (∀ t ≥ t₀, S ω t = S' (u ω).1.2 t + τ * streamPrefix 1 (u ω).1.1 t - σ * (u ω).2)) :
    StreamPair μ W {ω | 0 < value Q.test (clockTrace Q N I a (B ω) (S ω))}
      (fun ω => value P.test (clockTrace P N I a (B ω) (S ω))) P N I a τ σ R where
  ν := ν
  prob := inferInstance
  u := u
  law := hu
  A := {x | 0 < value Q.test (streamTrace Q N I a τ B₀ S₀ x)}
  measurable := measurableSet_lt measurable_const (measurable_stream_value Q N I a τ B₀ S₀)
  early := by
    filter_upwards [hE] with ω h
    simp only [early_stream_value Q N I a τ (B ω) (S ω) B₀ S₀
      (u ω).1.1 h.1 h.2 hN hd]
  B := B'
  S := S'
  measB := hb
  measS := hs
  late := by
    filter_upwards [hL] with ω h
    exact stream_split P N I a τ σ (u ω).2 (B ω) (S ω) (B' (u ω).1.2)
      (S' (u ω).1.2) (u ω).1.1 t₀ w h.1 h.2.1 h.2.2 hp ht

theorem separated_of_gap (P : Calendar) (t₀ w : ℕ) (hg : t₀-w < t₀)
    (hp : ∀ k ∈ P.test.K, ∀ t ∈ (P.test.W k).times, t ≤ t₀-w)
    (ht : ∀ t ∈ P.test.J.times, t₀ ≤ t) :
    separated P.test := by
  intro k hk t hu hj
  exact not_lt_of_ge (ht t hj) ((hp k hk t hu).trans_lt hg)

/-- The single-score law used by score_alternative follows from a
fresh coordinate in the scale path. The residual space W is fixed
independently of the length of the calendar. -/
theorem stream_marginal_law (P : Calendar) (N : ℕ → ℕ) (I a σ : ℝ)
    (B S : Ω → ℕ → ℝ) (t₀ w : ℕ) (ν : Measure W) [IsProbabilityMeasure ν]
    (u : Ω → W × ℝ) (hu : HasLaw u (ν.prod (gaussianReal 0 1)) μ)
    (B' S' : W → ℕ → ℝ)
    (hb : ∀ t, Measurable fun y => B' y t) (hs : ∀ t, Measurable fun y => S' y t)
    (hg : t₀-w < t₀)
    (hp : ∀ k ∈ P.test.K, ∀ t ∈ (P.test.W k).times, t ≤ t₀-w)
    (ht : ∀ t ∈ P.test.J.times, t₀ ≤ t)
    (hL : ∀ᵐ ω ∂μ,
      (∀ t, B ω t = B' (u ω).1 t) ∧
      (∀ t ≤ t₀-w, S ω t = S' (u ω).1 t) ∧
      (∀ t ≥ t₀, S ω t = S' (u ω).1 t - σ * (u ω).2))
    (A : Set ℝ) (hA : MeasurableSet A) :
    μ.real {ω | value P.test (clockTrace P N I a (B ω) (S ω)) ∈ A} =
      (ν.prod (gaussianReal 0 1)).real
        {p : W × ℝ | value P.test (injectFresh P.test
          (clockTrace P N I a (B' p.1) (S' p.1)) (σ * p.2)) ∈ A} := by
  let T := {p : W × ℝ | value P.test (clockTrace P N I a (B' p.1) (S' p.1)) + σ * p.2 ∈ A}
  have hm : MeasurableSet T := hA.preimage
    (((measurable_clock_value P N I a B' S' hb hs).comp measurable_fst).add
      (measurable_const.mul measurable_snd))
  have he : {ω | value P.test (clockTrace P N I a (B ω) (S ω)) ∈ A} =ᵐ[μ] u ⁻¹' T := by
    filter_upwards [hL] with ω h
    have hv := clock_value_shift P N I a (σ * (u ω).2) (B ω) (S ω) (B' (u ω).1)
      (S' (u ω).1) (fun t _ => h.1 (N t)) (fun k hk t hu => h.2.1 t (hp k hk t hu))
      (fun t hu => h.2.2 t (ht t hu))
    exact propext (by simp only [Set.mem_ofPred_eq, Set.mem_preimage, T, hv])
  simp only [injectFresh_value P.test (separated_of_gap P t₀ w hg hp ht)]
  unfold Measure.real
  rw [measure_congr he, ← Measure.map_apply_of_aemeasurable hu.aemeasurable hm, hu.map_eq]

end Irregular
