import SpikeTarget
import SpikeUniform
import FixedRough
import LateCriterion

open Real Filter Finset
noncomputable section
namespace Irregular

def lateSeries (q : Resets) (O : Set ℕ) (τ K : ℝ) (i : ℕ) :=
  lateCost K (observationCount O) (4*τ) τ (1/2) τ (q.s i) (lastDate q i)

def lateCrossing (q : Resets) (O : Set ℕ) (τ K : ℝ) (e : ℕ → ℕ → ℝ) (i : ℕ) :=
  blockChance (observationCount O) (q.s i-1) 0 τ (lateBand K (lastDate q i))
    (fun t => roughThreshold (observationCount O) (4*τ) (1/2) τ (q.s i) t + e i t)

def halfEnvelope (O : Set ℕ) :=
  ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-1/2*t| ≤ 129*√(t:ℝ)*roughRate t

theorem half_crossing_iff (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊)
    (O : Set ℕ) (ho : halfEnvelope O) {τ K : ℝ} (hτ : 0 < τ) (hK : 1 ≤ K)
    (e : ℕ → ℕ → ℝ) (he : ∀ᶠ i in atTop, ∀ t ∈ lateBand K (lastDate q i),
      |e i t| ≤ (q.s i:ℝ)^(2/3:ℝ)) :
    Summable (lateCrossing q O τ K e) ↔ Summable (lateSeries q O τ K) := by
  have h := late_criterion q hrec O (4*τ) τ 0 hτ (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ) ≤ 129) hK ho e he
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul,zero_add,Real.sqrt_sq hτ.le] at h
  exact h

structure MatchedMasks (q : Resets) (O U : Set ℕ) (A : ℕ → ℝ) : Prop where
  rough₁ : halfEnvelope O
  rough₂ : halfEnvelope U
  resets : ∀ i, observationCount O (q.s i) = observationCount U (q.s i)
  ends : ∀ i, observationCount O (lastDate q i) = observationCount U (lastDate q i)
  totals : ∀ i, observationCount O (lastDate q i) - observationCount O (q.s i-1) =
    observationCount U (lastDate q i) - observationCount U (q.s i-1)
  gap : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
    |(observationCount O t:ℝ)-observationCount U t| ≤ ε*√(t:ℝ) ∧
    |(observationCount O t:ℝ)-observationCount U t| ≤ ε*A t*√(t:ℝ)/roughRate t

theorem spike_gap_little (A : ℕ → ℝ) (hA : Tendsto A atTop atTop) :
    ∃ W : ℕ → ℝ, Tendsto W atTop atTop ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
      2*W t*√(t:ℝ)/roughRate t ≤ ε*√(t:ℝ) ∧
      2*W t*√(t:ℝ)/roughRate t ≤ ε*A t*√(t:ℝ)/roughRate t := by
  have hL : Tendsto roughRate atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  let W := fun t => min (√(A t)) (√(roughRate t))
  have hw : Tendsto W atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(Real.tendsto_sqrt_atTop.comp hA).eventually (eventually_ge_atTop b),
      (Real.tendsto_sqrt_atTop.comp hL).eventually (eventually_ge_atTop b)] with i h₁ h₂
    exact le_min h₁ h₂
  refine ⟨W,hw,?_⟩
  intro ε he
  have bound (x : ℝ) (hx : 0 ≤ x) (h : 2/ε ≤ √x) : 2*√x ≤ ε*x := by
    have h' := (div_le_iff₀ he).mp h
    exact (mul_le_mul_of_nonneg_right h' (sqrt_nonneg _)).trans_eq
      (by rw [mul_comm (√x), mul_assoc, ← sq, Real.sq_sqrt hx])
  filter_upwards [hw.eventually (eventually_ge_atTop (2/ε)),
    hL.eventually (eventually_gt_atTop 0), hA.eventually (eventually_ge_atTop 0)] with t hh hl ha
  have h₁ := (mul_le_mul_of_nonneg_left (min_le_right (√(A t)) (√(roughRate t))) zero_le_two).trans
    (bound _ hl.le (hh.trans (min_le_right _ _)))
  have h₂ := (mul_le_mul_of_nonneg_left (min_le_left (√(A t)) (√(roughRate t))) zero_le_two).trans
    (bound _ ha (hh.trans (min_le_left _ _)))
  exact ⟨(div_le_iff₀ hl).mpr ((mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg _)).trans_eq (by ring)),
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _)) hl.le⟩

theorem matched_spikes (q : Resets) (hq : q.s 0 = 1)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊)
    {τ : ℝ} (hτ : 0 < τ) (A : ℕ → ℝ) (hA : Tendsto A atTop atTop) :
    ∃ O U : Set ℕ, MatchedMasks q O U A ∧
      ∀ K : ℝ, 3 ≤ K → ¬ Summable (lateSeries q O τ K) ∧ Summable (lateSeries q U τ K) := by
  obtain ⟨W,hw,hsmall⟩ := spike_gap_little A hA
  obtain ⟨g⟩ := harmonic_groups_exist hw
  obtain ⟨hl,hh⟩ := height_envelopes g
  obtain ⟨O,ho,hop⟩ := spike_realize q hrec hτ _ hl
  obtain ⟨U,hu,hup⟩ := spike_realize q hrec hτ _ hh
  have hend := fun i => (ho i).2.trans (hu i).2.symm
  refine ⟨O,U,⟨spike_rough q hrec O hτ _ hl hop, spike_rough q hrec U hτ _ hh hup,
    fun i => (ho i).1.trans (hu i).1.symm,hend,block_count_eq q O U hq hend,?_⟩,?_⟩
  · intro ε he
    filter_upwards [hsmall ε he,spike_uniform_gap q hrec O U hτ g hw hl hh hop hup] with t h ht
    exact ⟨ht.trans h.1,ht.trans h.2⟩
  intro K hK
  exact ⟨fun h => lowHeight_not_summable g ((spike_target q hrec O hτ _ hl hop hK).mp h),
    (spike_target q hrec U hτ _ hh hup hK).mpr (highHeight_summable g)⟩

/-- One fixed schedule before the allowance is specified. Both the occupied
    series and the late crossing series separate, including either error sign. -/
theorem equal_totals_sharpness :
    ∃ q : Resets, q.s 0 = 1 ∧ q.δ = 1/1024 ∧ (∀ j, q.g j = (log 2/4)*j) ∧
      (∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊) ∧
      ∀ A : ℕ → ℝ, Tendsto A atTop atTop →
      ∃ O U : Set ℕ, MatchedMasks q O U A ∧
        ∀ K : ℝ, 3 ≤ K →
          ¬ Summable (lateSeries q O (log 2/4) K) ∧ Summable (lateSeries q U (log 2/4) K) ∧
          ∀ e : ℕ → ℕ → ℝ, (∀ᶠ i in atTop, ∀ t ∈ lateBand K (lastDate q i),
            |e i t| ≤ (q.s i:ℝ)^(2/3:ℝ)) →
            ¬ Summable (lateCrossing q O (log 2/4) K e) ∧
              Summable (lateCrossing q U (log 2/4) K e) := by
  obtain ⟨q,hq,hd,hg,hr⟩ := fixed_rough_exists
  refine ⟨q,hq,hd,hg,hr,?_⟩
  intro A hA
  have ht : 0 < log 2/4 := by positivity
  obtain ⟨O,U,H,h⟩ := matched_spikes q hq hr ht A hA
  refine ⟨O,U,H,?_⟩
  intro K hK
  obtain ⟨h₁,h₂⟩ := h K hK
  have hk : 1 ≤ K := by linarith
  exact ⟨h₁,h₂,fun e he =>
    ⟨fun h' => h₁ ((half_crossing_iff q hr O H.rough₁ ht hk e he).mp h'),
      (half_crossing_iff q hr U H.rough₂ ht hk e he).mpr h₂⟩⟩

end Irregular
