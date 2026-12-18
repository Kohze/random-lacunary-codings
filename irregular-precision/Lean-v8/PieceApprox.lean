import PieceChance
import PieceGrid
import DyadicAccumulation
import EndpointChance

open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Local inputs for a centered real path f and its Gaussian companion g.
    The endpoint error is an error of increments over one full piece.
    Only the original path needs a within-piece concentration hypothesis. -/
structure LocalApprox (μ : Measure Ω) (f g : Ω → ℕ → ℝ) where
  C : ℝ
  D : ℝ
  hC : 1 ≤ C
  hD : 0 < D
  intg : ∀ l k, k < pieceCount l → Integrable (fun ω => pieceError (f ω) (g ω) l k) μ
  error : ∀ l k, k < pieceCount l →
    (∫ ω, pieceError (f ω) (g ω) l k ∂μ) ≤ C * ((l:ℝ)+1) * (2:ℝ)^((l:ℝ)*(17/80))
  conc : ∀ l t : ℕ, 2^l ≤ t → t ≤ 2^(l+1) → ∀ x : ℝ, 0 < x →
    μ.real {ω | x < |oscillation (f ω) l t|} ≤ C * exp (-(x^2)/(D*2^((l:ℝ)*(17/20))))

theorem piece_approximation {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℕ → ℝ} {a : ℝ} (H : LocalApprox μ f (fun ω t => a * g ω t))
    (hg : ∀ᵐ ω ∂μ, ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, 2^l ≤ t → t ≤ 2^(l+1) →
      |oscillation (g ω) l t| ≤ ((l:ℝ)+1)*2^((l:ℝ)*(17/40))) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, t ≤ 2^(l+1) →
      |f ω t - a * g ω t| ≤ K * (2:ℝ)^((l:ℝ)*(11/25)) := by
  have hp := endpoint_pieces_eventually μ (fun l => range (pieceCount l))
    (fun l k ω => pieceError (f ω) (fun t => a * g ω t) l k)
    (zero_le_one.trans H.hC)
    (fun l => by
      rw [card_range]
      exact (piece_count_bound _).trans (le_mul_of_one_le_left (by positivity) H.hC))
    (fun l k hk => H.intg l k (mem_range.mp hk))
    (fun _ _ _ _ => abs_nonneg _)
    (fun l k hk => H.error l k (mem_range.mp hk))
  have hf := piece_chance_subgaussian μ (fun l t ω => oscillation (f ω) l t)
    zero_lt_one H.hD H.conc
  filter_upwards [hp,hf,hg] with ω h₁ h₂ h₃
  refine dyadic_accumulation (fun t => f ω t - a * g ω t)
    (show 0 ≤ 1+|a| by positivity) ?_
  filter_upwards [h₁,h₂,h₃] with l he hv hw
  intro t ht ht'
  apply (piece_triangle (f ω) (fun t => a * g ω t) l t ht').trans
  refine add_le_add he ?_
  have hh : oscillation (fun t => a * g ω t) l t = a * oscillation (g ω) l t := by
    unfold oscillation
    rw [mul_sub]
  rw [hh,abs_mul,add_mul 1 |a|,add_mul]
  apply add_le_add (hv t ht ht')
  rw [mul_assoc |a|]
  exact mul_le_mul_of_nonneg_left (hw t ht ht') (abs_nonneg _)

end Irregular
