import GeneralProfit
import GeneralDate
import GeneralLate
import ScoreEvent

open MeasureTheory Real Filter Finset
noncomputable section
namespace Irregular

def earlyException (q : Resets) (O : Set ℕ) (a τ d K : ℝ) (i : ℕ) :=
  {x | ∃ t : ℕ, 0 < t ∧ K*t ≤ (lastDate q i:ℝ) ∧
      d*(q.s i:ℝ)/2 < blockMotion (observationCount O) (q.s i-1) a τ t x}

def bandEvent (q : Resets) (O : Set ℕ) (I a τ θ d K : ℝ) (e : ℕ → ℕ → ℝ) (i : ℕ) :=
  {x | ∃ t ∈ lateBand K (lastDate q i),
    roughThreshold (observationCount O) I θ d (q.s i) t + e i t <
    blockMotion (observationCount O) (q.s i-1) a τ t x}

def bandError (q : Resets) (i _t : ℕ) := (q.s i:ℝ)^(2/3:ℝ)

theorem general_sandwich (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c)
    (O : Set ℕ) {I v χ τ γ θ C K : ℝ} (hi : 0 < I)
    (hg : 0 < γ) (hd : γ < χ) (ht : 0 < τ)
    (hθ : I*θ = χ) (hC : 1 ≤ C) (hg' : ∀ j, q.g j = γ*j)
    (ho : ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-θ*t| ≤ C*√(t:ℝ)*roughRate t)
    (hk : 1 ≤ K) (hb : 8*I*C*√c ≤ (χ-γ)*√K) :
    ∀ᶠ i in atTop,
      bandEvent q O I (√v) τ θ (χ-γ) K (bandError q) i ⊆
        pastBad q i ∪ generalBlock q O I v χ τ i ∧
      generalBlock q O I v χ τ i ⊆ pastBad q i ∪ earlyException q O (√v) τ (χ-γ) K i ∪
        bandEvent q O I (√v) τ θ (χ-γ) K (-bandError q) i := by
  have hp := general_past q hc hr O hi (sqrt_nonneg v) hg hd ht hθ hC hg' ho
  have he := general_early_rough q hc hr O hi (sub_pos.mpr hd) hC hk hb ho
  filter_upwards [hp,general_eligible q hc hr hk,history_absorb q (sub_pos.mpr hd),he]
    with i h hl ha hu
  constructor
  · rintro x ⟨t,ht',hx⟩
    by_cases hn : x ∈ pastBad q i
    · exact Or.inl hn
    obtain ⟨h₁,h₂,h₃⟩ := hl t ht'
    refine Or.inr ((general_event_iff q O I v χ τ (χ-γ) θ hθ i x).mpr ⟨t,h₁,h₂,h₃,?_⟩)
    unfold bandError at hx
    linarith only [hx,(abs_le.mp (h x hn)).1]
  intro x hx
  by_cases hn : x ∈ pastBad q i
  · exact Or.inl (Or.inl hn)
  obtain ⟨t,h₁,h₂,_,h'⟩ := (general_event_iff q O I v χ τ (χ-γ) θ hθ i x).mp hx
  have hs := (abs_le.mp (h x hn)).2
  by_cases hl' : t ∈ lateBand K (lastDate q i)
  · refine Or.inr ⟨t,hl',?_⟩
    simp only [Pi.neg_apply,bandError]
    linarith only [hs,h']
  have ht' := (block_bounds q i).1.trans_le h₁
  have hK : K*t ≤ (lastDate q i:ℝ) := le_of_not_ge fun hh =>
    hl' (mem_filter.mpr ⟨mem_Icc.mpr ⟨ht',h₂⟩,hh⟩)
  refine Or.inl (Or.inr ⟨t,ht',hK,?_⟩)
  unfold roughThreshold at h'
  linarith only [hs,ha.2,h',hu t h₁ h₂ hl']

theorem general_explicit_test (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c)
    (O : Set ℕ) {I v χ τ γ θ C K : ℝ} (hi : 0 < I) (hv : 0 ≤ v)
    (hg : 0 < γ) (hd : γ < χ) (ht : 0 < τ)
    (hθ : I*θ = χ) (hC : 1 ≤ C) (hg' : ∀ j, q.g j = γ*j)
    (ho : ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-θ*t| ≤ C*√(t:ℝ)*roughRate t)
    (hk : 1 ≤ K) (hb : 8*I*C*√c ≤ (χ-γ)*√K) (hb' : 64*c*(v+τ^2) ≤ (χ-γ)^2*K) :
    Summable (maskedMass q O I v χ τ) ↔
      Summable (fun i => lateCost K (observationCount O) I (√(v*θ+τ^2)) θ (χ-γ)
        (q.s i) (lastDate q i)) := by
  have hθ' : 0 ≤ θ := nonneg_of_mul_nonneg_right (hθ.symm ▸ (hg.trans hd).le) hi
  have hs := general_sandwich q hc hr O (v:=v) hi hg hd ht hθ hC hg' ho hk hb
  have hn := past_bad_summable q
  have H (e : ℕ → ℕ → ℝ) (he : ∀ i t, |e i t| ≤ (q.s i:ℝ)^(2/3:ℝ)) :
      (Summable fun i => canonicalWalk.real (bandEvent q O I (√v) τ θ (χ-γ) K e i)) ↔
        Summable (fun i => lateCost K (observationCount O) I (√(v*θ+τ^2)) θ (χ-γ)
          (q.s i) (lastDate q i)) := by
    have h := general_late_criterion q hc hr O I (χ-γ) (√v) ht hθ' hC hk ho e
      (Eventually.of_forall fun i t _ => he i t)
    rw [Real.sq_sqrt hv] at h
    exact h
  have he (i t : ℕ) : 0 ≤ bandError q i t := by unfold bandError; positivity
  constructor
  · intro h
    have ha : Summable fun i => canonicalWalk.real (generalBlock q O I v χ τ i) := block_charge q O h
    apply (H (bandError q) (fun i t => (abs_of_nonneg (he i t)).le)).mp
    refine (hn.add ha).of_norm_bounded_eventually_nat ?_
    filter_upwards [hs] with i hh
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono hh.1).trans (measureReal_union_le _ _)
  intro h
  have hsize := (general_size q hc hr).mono fun _ hh => hh.1
  have ha : Summable fun i => canonicalWalk.real (earlyException q O (√v) τ (χ-γ) K i) :=
    general_early q hc hsize O _ ht (sub_pos.mpr hd) hk (by rwa [Real.sq_sqrt hv])
  have hl := (H (-bandError q) (fun i t => (abs_neg _).trans_le (abs_of_nonneg (he i t)).le)).mpr h
  apply (general_event_test q O I v χ ht).mpr
  filter_upwards [eventual_no_hits hn,eventual_no_hits ha,eventual_no_hits hl] with x hx hy hz
  filter_upwards [hs,hx,hy,hz] with i hh ha' hb₁ hb₂
  exact fun h' => (hh.2 h').elim (fun hh' => hh'.elim ha' hb₁) hb₂

end Irregular
