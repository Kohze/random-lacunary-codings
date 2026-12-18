import StreamPair
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular
variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
private theorem fresh_compare {G v σ z : ℝ} (b : ℝ) (hs : 0 < σ) (h : G = v + σ * z) :
    b < G ↔ (b - v) / σ < z := by
  rw [h, div_lt_iff₀ hs]
  constructor <;> intro he <;> linarith

set_option maxHeartbeats 250000 in
theorem stream_covariance {μ : Measure Ω} {E : Set Ω} {G : Ω → ℝ}
    {P : Calendar} {N : ℕ → ℕ} {I a τ σ : ℝ} {R : ℕ}
    (H : StreamPair μ W E G P N I a τ σ R) (n : ℕ → ℕ) (g : ℕ) (b : ℝ)
    {r c : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hr' : r < 1) (hc : 0 < c)
    (hN : ∀ t, N t ≤ t)
    (hn : ∀ k ∈ P.test.K, P.prev k ≤ n k ∧ ∀ t ∈ (P.test.W k).times, t ≤ n k)
    (hsep : ∀ i ∈ P.test.K, ∀ k ∈ P.test.K, i < k → √(n i : ℝ) ≤ r * √(n k : ℝ))
    (hub : ∀ k ∈ P.test.K, (n k : ℝ) ≤ R * (2:ℝ)^g)
    (hσ : c * √((R:ℝ) * 2^g) ≤ σ) :
    let F := {ω | b < G ω}
    |μ.real (E ∩ F) - μ.real E * μ.real F| ≤
      lagCoeff a τ r c * ((1+(g:ℝ)) * (1/√2)^g) * √(μ.real E * μ.real F) := by
  let _ : IsProbabilityMeasure H.ν := H.prob
  intro F
  have hs : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  let f : (Fin (2*R) → ℝ) × W → ℝ :=
    fun p => streamLevel P N I a τ b σ (H.B p.2) (H.S p.2) p.1
  have hf : Measurable f := measurable_stream_level (Ω := (Fin (2*R) → ℝ) × W) (R := R) P N I a τ b σ
    (fun p => H.B p.2) (fun p => H.S p.2) Prod.fst
    (fun t => (H.measB t).comp measurable_snd)
    (fun t => (H.measS t).comp measurable_snd) measurable_fst
  let d := streamCost (R := R) P n a τ σ
  have hnorm : √(∑ i, d i ^ 2) ≤ lagCoeff a τ r c * ((1+(g:ℝ)) * (1/√2)^g) :=
    stream_slope_bound (R := R) P n a τ g hR hr hr' hc hsep hub hσ
  have hl : ∀ y, AxisLip (fun x => f (x,y)) d :=
    fun w => stream_axis_lip (R := R) P N n I a τ b hs (H.B w) (H.S w) hN hn
  have hd : ∀ i, 0 ≤ d i := stream_cost_nonneg (R := R) P n a τ hs
  refine pair_covariance (μ := μ) (E := E) (F := F) (f := f) (A := H.A) (n := 2*R)
    H.ν H.u H.law H.measurable hf d hd hl hnorm H.early ?_
  filter_upwards [H.late] with ω h
  exact fresh_compare b hs h

end Irregular
