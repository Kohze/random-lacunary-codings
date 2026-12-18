import BoundedTail
import LocalTransfer
import MaskedPiece
import CopyError

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped Classical
noncomputable section
namespace Irregular
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : ℕ → Ω → ℝ}

def centeredLetters (Y : ℕ → Ω → ℝ) (O : Set ℕ) (m : ℝ) (ω : Ω) (t : ℕ) :=
  maskedSum Y O ω t - m * observationCount O t

def comparisonPath (X : ℕ → Ω → ℝ) (O : Set ℕ) (z : ℕ) (a : ℝ) (ω : Ω) (t : ℕ) :=
  a * streamWalk z (fun i => X i ω) (observationCount O t)

/-- A local coupling with bounded independent real letters. Its only
    quantitative coupling condition is the one-piece mean error. -/
structure EndpointCoupling (μ : Measure Ω) (X Y : ℕ → Ω → ℝ) (O : Set ℕ)
    (z : ℕ) (m a : ℝ) where
  low : ℝ
  high : ℝ
  K : ℝ
  width : low < high
  bound : 2 ≤ K
  indep : iIndepFun Y μ
  meas : ∀ i, Measurable (Y i)
  bounded : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc low high
  mean : ∀ i, (∫ ω, Y i ω ∂μ) = m
  intg : ∀ l k, k < pieceCount l → Integrable (fun ω =>
    pieceError (centeredLetters Y O m ω) (comparisonPath X O z a ω) l k) μ
  error : ∀ l k, k < pieceCount l →
    (∫ ω, pieceError (centeredLetters Y O m ω) (comparisonPath X O z a ω) l k ∂μ) ≤
      K * ((l:ℝ)+1) * (2:ℝ)^((l:ℝ)*(17/80))

theorem endpoint_to_local {O : Set ℕ} {z : ℕ} {m a : ℝ}
    (H : EndpointCoupling μ X Y O z m a) :
    Nonempty (LocalApprox μ (centeredLetters Y O m) (comparisonPath X O z a)) := by
  obtain ⟨D,hD,h⟩ := bounded_absolute_tail H.width H.indep H.meas H.bounded H.mean
  refine ⟨⟨H.K,D,(by linarith [H.bound]),hD,H.intg,H.error,?_⟩⟩
  intro l t ht _ x hx
  have he : (fun ω => oscillation (centeredLetters Y O m ω) l t) =
      fun ω => ∑ j ∈ (Ioc (pieceBase l t) t).filter (fun j => j ∈ O), (Y j ω - m) :=
    funext fun ω => masked_piece_oscillation Y O ω m ht
  simp_rw [show ∀ ω, oscillation (centeredLetters Y O m ω) l t =
    ∑ j ∈ (Ioc (pieceBase l t) t).filter (fun j => j ∈ O), (Y j ω - m)
    from fun ω => congrFun he ω]
  exact (h _ _ (by positivity) (masked_piece_card O ht) x hx).trans
    (mul_le_mul_of_nonneg_right H.bound (exp_pos _).le)

theorem endpoint_path_error (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    {O : Set ℕ} {z : ℕ} {m a : ℝ}
    (H : EndpointCoupling μ X Y O z m a) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, t ≤ 2^(l+1) →
      |maskedSum Y O ω t - observed (observationCount O) m a
        (streamWalk z (fun i => X i ω)) t| ≤ K * (2:ℝ)^((l:ℝ)*(11/25)) := by
  obtain ⟨h⟩ := endpoint_to_local H
  have hr := piece_approximation (a := a)
    (g := fun ω t => streamWalk z (fun i => X i ω) (observationCount O t)) h
    (piece_walk_fluctuation hm hi hl z _ (observationCount_gap O))
  simpa only [observed,sub_add_eq_sub_sub,centeredLetters] using hr

end Irregular
