import WindowUniform
import WindowSqueeze
import WalkEvent
open Real Filter MeasureTheory
noncomputable section
namespace Lacunary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : ℕ → Ω → ℝ} {w w' : ℝ → ℝ} {c C K R τ : ℝ}

/-- Uniform relative asymptotics under a weaker separation condition.
A unit of separation in log time suffices, even for varying endpoints. -/
theorem lemma18_direct (W : StandardWalk P Z R) (hτ : 0 < τ)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 0 < C) (hK : 0 ≤ K)
    (hw : ∀ᶠ x in atTop, 1 ≤ w x ∧ w x ≤ C * log x ∧
      HasDerivAt w (w' x) x ∧ |w' x| ≤ C*x^2) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℝ in atTop, ∀ r₁ r₂ : ℝ,
      c ≤ r₁ → 1 ≤ log N * (r₂-r₁) → r₂ ≤ 1 → ∀ e : ℕ → ℝ,
      (∀ j, |e j| ≤ K/log (log N)) →
      |(P.map (fun ω j => τ * ∑ i ∈ Finset.range j, Z i ω)).real
          (avoidBoundary w τ N r₁ r₂ e) / exp (-windowIntegral w N r₁ r₂) - 1| < δ := by
  intro δ hδ
  obtain ⟨M,D,hwin⟩ := uniform_windows hc hc' hC hK W.pos hw
  have hlo := (loss_lower_limit W.pos M D (4*(K+1))).eventually
    (lt_mem_nhds (show 1-δ < 1 by linarith))
  have hhi := (loss_upper_limit W.pos M D (4*(K+1))).eventually
    (gt_mem_nhds (show 1 < 1+δ by linarith))
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually hwin,
    tendsto_log_atTop.eventually hlo,tendsto_log_atTop.eventually hhi] with N hN hF hlo' hhi'
  intro r₁ r₂ h₁ hgap h₂ e he
  have ht := log_pos hN
  have hp := hc.trans_le h₁
  have hp' : 0 < r₂ := by
    have h := pos_of_mul_pos_right (zero_lt_one.trans_le hgap) ht.le
    linarith
  have F := hF (log N*r₁) (log N*r₂)
    (by rw [mul_comm c]; exact mul_le_mul_of_nonneg_left h₁ ht.le)
    (by rwa [← mul_sub]) (mul_le_of_le_one_right ht.le h₂)
  have h := F.squeeze W he
  rw [walk_event_mass W hτ hN,windowIntegral_eq w hN hp hp',exp_neg,div_inv_eq_mul,abs_lt]
  have hlow := lt_of_lt_of_le hlo' h.1
  have hhigh := lt_of_le_of_lt h.2 hhi'
  constructor
  · rw [lt_sub_iff_add_lt,add_comm,← sub_eq_add_neg]
    exact hlow
  · rw [sub_lt_iff_lt_add, add_comm δ]
    exact hhigh

/-- Lemma 18 with the paper's fixed positive lower bounds and growth condition. -/
theorem lemma18 (W : StandardWalk P Z R) (hτ : 0 < τ)
    (hc : 0 < c) (hK : 0 < K) {c₀ : ℝ} (hc₀ : 0 < c₀) (hC : 0 < C)
    (hw : ∀ᶠ x in atTop, c₀ * log x ≤ w x ∧ w x ≤ C * log x ∧
      HasDerivAt w (w' x) x ∧ |w' x| ≤ C*x^2) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℝ in atTop, ∀ r₁ r₂ : ℝ,
      c ≤ r₁ → c ≤ r₂-r₁ → r₂ ≤ 1 → ∀ e : ℕ → ℝ,
      (∀ j, |e j| ≤ K/log (log N)) →
      |(P.map (fun ω j => τ * ∑ i ∈ Finset.range j, Z i ω)).real
          (avoidBoundary w τ N r₁ r₂ e) / exp (-windowIntegral w N r₁ r₂) - 1| < δ := by
  have hreg : ∀ᶠ x in atTop, 1 ≤ w x ∧ w x ≤ C * log x ∧
      HasDerivAt w (w' x) x ∧ |w' x| ≤ C*x^2 := by
    filter_upwards [hw,tendsto_log_atTop.eventually (eventually_ge_atTop (1/c₀))] with x hx hx'
    exact ⟨le_trans (by rw [mul_comm]; exact (div_le_iff₀ hc₀).mp hx') hx.1,hx.2⟩
  intro δ hδ
  have h := lemma18_direct W hτ (lt_min hc zero_lt_one) (min_le_right c 1) hC hK.le hreg δ hδ
  filter_upwards [h,tendsto_log_atTop.eventually (eventually_ge_atTop (1/c))] with N hN hN'
  intro r₁ r₂ h₁ hgap h₂
  have ht := (one_div_pos.mpr hc).le.trans hN'
  exact hN r₁ r₂ ((min_le_left _ _).trans h₁) (((div_le_iff₀ hc).mp hN').trans
    (mul_le_mul_of_nonneg_left hgap ht)) h₂

end Lacunary
