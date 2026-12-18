import LongBudget
import ShortPrefix
import MarginCost
import CapTransient
import CopyTransfer

open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace Irregular

def safePrefixes (q : Resets) (F V : ℕ → ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ t ∈ (blockWindow q k).times,
    budget (blockWindow q) (fun j t => F t-F (q.s j-1)) V (fun j => q.g (lastDate q j+1)) k +
      (F t-F (q.s k-1)-V t) ≤ -(t:ℝ)^(1/3:ℝ)

/-- From the tested unrounded scores to the actual integer budget, uniformly
    over every prefix of every sufficiently late block, including short ones. -/
theorem all_prefixes (q : Resets) (F S V : ℕ → ℝ) {D χ γ L : ℝ}
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hd : 4*q.δ*(1+χ+L) < χ-γ) (hx : γ < χ)
    (hf : ∀ i t : ℕ, i ≤ t → F t-F i ≤ L*((t:ℝ)-i))
    (hs : Tendsto (fun t : ℕ => V t/(t:ℝ)) atTop (𝓝 χ))
    (hg : ∀ j : ℕ, q.g j ≤ γ*j)
    (hD : 0 ≤ D) (hV : ∀ t, |V t-S t| ≤ D * log (2+(t:ℝ)))
    (h : ∀ᶠ u in cofinite, Negative (exactCalendar q u).test
      (cumulativeTrace (exactCalendar q u) F S) (2*resetBuffer q u)) :
    safePrefixes q F V := by
  let P := fun j t => F t-F (q.s j-1)
  let G := fun j => q.g (lastDate q j+1)
  have hG : ∀ k, G k ≤ γ*((lastDate q k:ℝ)+1) := fun k => by
    simpa only [Nat.cast_add,Nat.cast_one,G] using hg (lastDate q k+1)
  have hzero := short_block_zero q F V hγ hL hd hx hf hs hg
  obtain ⟨C,hc,hB⟩ := long_budget q P S V hD hV
    (hzero.mono fun _ hz hlt => hz (not_le.mpr hlt))
  obtain ⟨m,hm⟩ := eventually_atTop.mp (prefix_cost hc hD)
  apply cap_transient q P V G hγ hG
  · filter_upwards [good_blocks q h,eventually_ge_atTop m] with k hk hkm t ht he
    obtain ⟨ha,hb⟩ := mem_Icc.mp ht
    obtain ⟨u,hu,ht'⟩ := date_eligible q ha hb he
    have hn := hk u hu t ht'
    change (∑ j ∈ longBlocks q u.val.2,
      profit (blockWindow q j) (P j) S (q.g (lastDate q j+1))) +
      (P u.val.2 t-S t) < -(2*resetBuffer q u) at hn
    rw [hu] at hn
    have ht₀ : (q.s k:ℝ) ≤ t := by exact_mod_cast ha
    have hlog : C*(log (2+(q.s k:ℝ)))^2 ≤ C*(log (2+(t:ℝ)))^2 := by
      have hnon : 0 ≤ log (2+(q.s k:ℝ)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (q.s k)])
      gcongr
    have hh := hm t ((hkm.trans (q.mono.id_le k)).trans ha)
    have hg' := hB k
    unfold G
    linarith only [hg',hn,hh,hlog,(abs_le.mp (hV t)).1,physical_buffer q u ht']
  filter_upwards [short_prefix q F V hγ hL hd hx hf hs] with k hk t ht he
  exact hk t ht (not_le.mpr he)

theorem coupled_safe {Ω : Type*} [MeasurableSpace Ω]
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
    (V : Ω → ℕ → ℝ) {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hd : 4*q.δ*(1+χ+M) < χ-γ) (hx : γ < χ) (hq : ∀ j : ℕ, q.g j ≤ γ*j)
    (hp : ∀ᵐ ω ∂μ, (∀ i t : ℕ, i ≤ t →
        maskedSum L O ω t-maskedSum L O ω i ≤ M*((t:ℝ)-i)) ∧
      Tendsto (fun t : ℕ => V ω t/(t:ℝ)) atTop (𝓝 χ) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t, |V ω t-maskedSum A Set.univ ω t| ≤ D*log (2+(t:ℝ)))
    (hc : Summable (maskedMass q O I v χ τ)) :
    ∀ᵐ ω ∂μ, safePrefixes q (maskedSum L O ω) (V ω) := by
  filter_upwards [hp,masked_copy_alternative hm hi hl q O I v χ hτ
    L L' A A' E hs hL hA hf hg] with ω h h'
  obtain ⟨hl',ht,D,hD,hV⟩ := h
  exact all_prefixes q _ _ _ hγ hM hd hx hl' ht hq hD hV (h'.1 hc)

end Irregular
