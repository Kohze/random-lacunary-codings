import TrimSelection
import TrimBudget
import AllPrefixes

open Filter Real Finset MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace Irregular

/-- Every fixed deletion of initial blocks is allowed. A uniform
    one-sided shift of the slab coordinates is harmless. -/
theorem trimmed_frequent (q : Resets) (O : Set ℕ) (F S V : ℕ → ℝ) {L D : ℝ}
    (hl : 0 ≤ L) (hd : 0 ≤ D)
    (hf : ∀ i t : ℕ, i ≤ t → F t-F i ≤ L*((observationCount O t:ℝ)-observationCount O i))
    (hV : ∀ t, V t ≤ S t+D)
    (hs : ∃ᶠ u in cofinite, Selected (exactCalendar q u).test
      (cumulativeTrace (exactCalendar q u) F S) (2*resetBuffer q u)) :
    ∀ m : ℕ, ∃ᶠ u in cofinite, trimmedTicket q O F V (q.s m) u := by
  intro m
  obtain ⟨C,hc,h⟩ := trim_loss O F (q.s m) (q.s m) hl hf
  exact (hs.and_eventually (trim_budget q (add_nonneg hc hd))).mono
    (fun u hu => ticket_of_selection q O F S V m hd hc hV h u hu.2 hu.1)

theorem count_to_date (O : Set ℕ) (F : ℕ → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ i t : ℕ, i ≤ t → F t-F i ≤ M*((observationCount O t:ℝ)-observationCount O i)) :
    ∀ i t : ℕ, i ≤ t → F t-F i ≤ M*((t:ℝ)-i) := by
  intro i t h
  apply (hf i t h).trans
  apply mul_le_mul_of_nonneg_left _ hm
  have hh := observationCount_gap O i t h
  have he : observationCount O t + i ≤ t + observationCount O i := by omega
  have h' : (observationCount O t:ℝ) + i ≤ t + (observationCount O i:ℝ) := by exact_mod_cast he
  linarith

/-- The two combinatorial outputs needed by the coding argument. Existence
    of the joint approximation and the analytic likelihood estimates are
    separate requirements. -/
theorem copied_prefix_alternative {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (q : Resets) (O : Set ℕ) (I v χ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (L L' A A' : ℕ → Ω → ℝ) (E : ℕ → Set Ω)
    (hs : Summable fun j => μ.real (E j))
    (hL : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, L j ω = L' j ω)
    (hA : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, |A j ω - A' j ω| ≤ 1/(j:ℝ)^2)
    (hf : EndpointCoupling μ X L' O 0 I (√v))
    (hg : EndpointCoupling μ X A' Set.univ 1 χ τ)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hd : 4*q.δ*(1+χ+M) < χ-γ) (hx : γ < χ) (hq : ∀ j : ℕ, q.g j ≤ γ*j)
    (hp : ∀ᵐ ω ∂μ, ∀ i t : ℕ, i ≤ t → maskedSum L O ω t-maskedSum L O ω i ≤
        M*((observationCount O t:ℝ)-observationCount O i)) :
    ∀ᵐ ω ∂μ,
      (Summable (maskedMass q O I v χ τ) → ∀ V : ℕ → ℝ,
        Tendsto (fun t : ℕ => V t/(t:ℝ)) atTop (𝓝 χ) →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ t, |V t-maskedSum A Set.univ ω t| ≤ D*log (2+(t:ℝ))) →
        safePrefixes q (maskedSum L O ω) V) ∧
      (¬ Summable (maskedMass q O I v χ τ) → ∀ V : ℕ → ℝ,
        (∃ D : ℝ, 0 ≤ D ∧ ∀ t, V t ≤ maskedSum A Set.univ ω t+D) →
        ∀ m : ℕ, ∃ᶠ u in cofinite, trimmedTicket q O (maskedSum L O ω) V (q.s m) u) := by
  filter_upwards [hp,masked_copy_alternative hm hi hl q O I v χ hτ
    L L' A A' E hs hL hA hf hg] with ω h h'
  constructor
  · rintro hc V hv ⟨D,hD,hV⟩
    exact all_prefixes q _ _ _ hγ hM hd hx (count_to_date _ _ hM h) hv hq hD hV (h'.1 hc)
  rintro hc V ⟨D,hD,hV⟩
  exact trimmed_frequent q O _ _ _ hM hD h hV (h'.2 hc)

end Irregular
