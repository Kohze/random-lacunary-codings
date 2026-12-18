import HistoryBridge

open Real Filter MeasureTheory Finset
noncomputable section
namespace Irregular

/-- Occupied cells determine the entire Gaussian score series for a
    critical half-density model. No assumption of independent block events. -/
theorem full_rough_criterion (q : Resets) (hr : roughRecurrence q)
    (O : Set ℕ) (ho : halfEnvelope O) {τ K : ℝ} (ht : 0 < τ)
    (hg : ∀ j, q.g j = τ*j) (hK : wideFactor ≤ K) :
    Summable (maskedMass q O (4*τ) 0 (2*τ) τ) ↔ Summable (lateSeries q O τ K) := by
  have hk : 1 ≤ K := le_trans (by unfold wideFactor; norm_num) hK
  have hs := score_sandwich q hr O ho ht hg hK
  have hn : Summable fun i => canonicalWalk.real (noisyHistory q i) := history_noise q
  have ht' (i : ℕ) : 0 ≤ resetError q i := by unfold resetError; positivity
  constructor
  · intro h
    have hb : Summable fun i => canonicalWalk.real (scoreBlock q O τ i) := block_charge q O h
    refine (half_crossing_iff q hr O ho ht hk (fun i _ => resetError q i)
      (Eventually.of_forall fun i _ _ => (abs_of_nonneg (ht' i)).le)).mp ?_
    refine (hn.add hb).of_norm_bounded_eventually_nat ?_
    filter_upwards [hs] with i hi
    rw [← late_event_measure,Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono hi.1).trans (measureReal_union_le _ _)
  intro h
  have he : Summable fun i => canonicalWalk.real (earlyError q i) := early_crossing q hr
  have hl : Summable fun i => canonicalWalk.real (lateEvent q O τ K (fun i _ => -resetError q i) i) := by
    simp_rw [late_event_measure]
    exact (half_crossing_iff q hr O ho ht hk _ (Eventually.of_forall fun i _ _ =>
      (abs_neg _).trans_le (abs_of_nonneg (ht' i)).le)).mpr h
  apply (block_event_test q O ht).mpr
  filter_upwards [eventual_no_hits hn,eventual_no_hits he,eventual_no_hits hl] with x hx hy hz
  filter_upwards [hs,hx,hy,hz] with i hi ha hb hc
  exact fun h' => (hi.2 h').elim (fun h'' => h''.elim ha hb) hc

/-- Stability for the actual Gaussian score series, at the triple-log scale. -/
theorem full_rough_stability (q : Resets) (hr : roughRecurrence q)
    (O U : Set ℕ) (ho : halfEnvelope O) (hu : halfEnvelope U) {τ C : ℝ} (ht : 0 < τ)
    (hg : ∀ j, q.g j = τ*j)
    (hgap : ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-observationCount U t| ≤
      C*√(t:ℝ)/roughRate t) :
    Summable (maskedMass q O (4*τ) 0 (2*τ) τ) ↔
      Summable (maskedMass q U (4*τ) 0 (2*τ) τ) := by
  have hk : 1 ≤ wideFactor := by unfold wideFactor; norm_num
  rw [full_rough_criterion q hr O ho ht hg (le_refl wideFactor),
    full_rough_criterion q hr U hu ht hg (le_refl wideFactor)]
  have hD : 1 ≤ max 129 C := le_max_of_le_left (by norm_num)
  have H (B : Set ℕ) (h : halfEnvelope B) : ∀ᶠ t : ℕ in atTop,
      |(observationCount B t:ℝ)-1/2*t| ≤ max 129 C*√(t:ℝ)*roughRate t := by
    unfold halfEnvelope at h
    filter_upwards [h] with t ht'
    exact ht'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)) (sqrt_nonneg _))
  refine late_cost_stability q hr O U τ (by positivity : 0 ≤ 4*τ) ht hD hk (H _ ho) (H _ hu) ?_
  filter_upwards [hgap] with t hh
  exact hh.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)) (sqrt_nonneg _))

/-- Equal block totals and opposite full Gaussian series. Resets and parameters
    are chosen once, before the allowance function is specified. -/
theorem full_equal_totals_sharpness :
    ∃ q : Resets, q.s 0 = 1 ∧ q.δ = 1/1024 ∧ (∀ j, q.g j = (log 2/4)*j) ∧
      roughRecurrence q ∧ ∀ A : ℕ → ℝ, Tendsto A atTop atTop →
      ∃ O U : Set ℕ, MatchedMasks q O U A ∧
        ¬ Summable (maskedMass q O (log 2) 0 (log 2/2) (log 2/4)) ∧
          Summable (maskedMass q U (log 2) 0 (log 2/2) (log 2/4)) := by
  obtain ⟨q,hq,hd,hg,hr,h⟩ := equal_totals_sharpness
  refine ⟨q,hq,hd,hg,hr,?_⟩
  intro A hA
  obtain ⟨O,U,H,hh⟩ := h A hA
  obtain ⟨ha,hb,_⟩ := hh wideFactor (by unfold wideFactor; norm_num)
  have test (B : Set ℕ) (hB : halfEnvelope B) :=
    full_rough_criterion q hr B hB (by positivity : 0 < log 2/4) hg (le_refl wideFactor)
  simp only [show 4*(log 2/4) = log 2 by ring,show 2*(log 2/4) = log 2/2 by ring] at test
  exact ⟨O,U,H,fun h' => ha ((test O H.rough₁).mp h'),(test U H.rough₂).mpr hb⟩

end Irregular
