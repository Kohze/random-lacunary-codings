import DriftTest

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

/-- Each completed block can earn at most its full information drift,
    even when the report precision preserves the whole prefix. -/
theorem drift_upper (q : Resets) (O : Set ℕ) {I : ℝ} (hI : 0 ≤ I)
    (χ : ℝ) (u : Eligible q) :
    ∃ t ∈ eligibleTimes q u.val,
      driftScore q O I χ u ≤ I * observationCount O t - χ * t := by
  let N := observationCount O
  let Z := driftTrace q O I χ u
  let P := exactCalendar q u
  let f := fun k => (N (lastDate q k) : ℝ) - N (q.s k - 1)
  have hm : Monotone N := observationCount_mono O
  have hp (k) : profit (P.test.W k) (Z.F k) Z.S (P.test.G k) ≤ I * f k := by
    have hn : (N (q.s k - 1) : ℝ) ≤ N (lastDate q k) :=
      Nat.cast_le.mpr (hm ((Nat.sub_le _ _).trans (block_bounds q k).2))
    refine profit_le _ _ _ _ _ (mul_nonneg hI (sub_nonneg.mpr hn)) ?_
    intro t ht
    rw [net_eq_min]
    apply min_le_of_left_le
    change I * N t - I * N (q.s k - 1) ≤ I * ((N (lastDate q k) : ℝ) - N (q.s k - 1))
    rw [mul_sub]
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hm (mem_Icc.mp ht).2)) hI) le_rfl
  obtain ⟨t,ht,he⟩ := peak_witness P.test.J (fun t => Z.f t - Z.S t)
  refine ⟨t,ht,?_⟩
  change score P.test.K P.test.W P.test.J Z.F Z.f Z.S P.test.G ≤ _
  unfold score
  rw [he]
  refine (add_le_add (sum_le_sum (fun k _ => hp k)) le_rfl).trans ?_
  rw [← mul_sum]
  have hb := mul_le_mul_of_nonneg_left (longBlocks_terminal_drift q N hm u t) hI
  change I * (∑ k ∈ longBlocks q u.val.2, f k) +
    ((I * N t - I * N (q.s u.val.2-1)) - χ*t) ≤ I * N t - χ*t
  unfold f
  linarith only [hb]

theorem subcritical_mass (q : Resets) (O : Set ℕ) {I χ τ ε : ℝ}
    (v : ℝ) (hI : 0 ≤ I) (hτ : 0 < τ) (he : 0 < ε)
    (h : ∀ᶠ t : ℕ in atTop, I * observationCount O t ≤ (χ - ε) * t) :
    Summable (maskedMass q O I v χ τ) := by
  apply (drift_test q O I v χ hτ he).1
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  filter_upwards [eligible_times_late q m] with u hu
  obtain ⟨t,ht,hb⟩ := drift_upper q O hI χ u
  have ht' : (firstTest q u : ℝ) ≤ t := Nat.cast_le.mpr (min'_le _ _ ht)
  linarith only [hb,hm t (hu t ht), mul_le_mul_of_nonneg_left ht' he.le]

theorem zero_density_mass (q : Resets) (O : Set ℕ) {I χ τ : ℝ}
    (v : ℝ) (hI : 0 ≤ I) (hχ : 0 < χ) (hτ : 0 < τ)
    (h : Tendsto (fun t : ℕ => (observationCount O t : ℝ) / t) atTop (nhds 0)) :
    Summable (maskedMass q O I v χ τ) := by
  apply subcritical_mass q O v hI hτ (half_pos hχ)
  have h' := h.const_mul I
  rw [mul_zero] at h'
  filter_upwards [h'.eventually (gt_mem_nhds (half_pos hχ)), eventually_gt_atTop 0] with t ht hp
  rw [← mul_div_assoc] at ht
  have hp' : (0:ℝ) < t := by exact_mod_cast hp
  linarith only [(div_lt_iff₀ hp').mp ht]


/-- An opposite control. A single terminal prefix with a fixed
    excess per unit of physical time already suffices infinitely often. -/
theorem terminal_excess_mass (q : Resets) (O : Set ℕ) {I χ τ ε : ℝ}
    (v : ℝ) (hτ : 0 < τ) (he : 0 < ε)
    (h : ∃ᶠ u : Eligible q in cofinite, ∃ t ∈ eligibleTimes q u.val,
      (χ+ε) * t ≤ I * ((observationCount O t:ℝ) - observationCount O (q.s u.val.2-1))) :
    ¬ Summable (maskedMass q O I v χ τ) := by
  apply (drift_test q O I v χ hτ he).2
  refine h.mono fun u hu => ?_
  obtain ⟨t,ht,hb⟩ := hu
  have ht' : (firstTest q u : ℝ) ≤ t := Nat.cast_le.mpr (min'_le _ _ ht)
  let T := (exactCalendar q u).test
  let Z := driftTrace q O I χ u
  change _ ≤ score T.K T.W T.J Z.F Z.f Z.S T.G
  unfold score
  refine le_trans ?_ (le_add_of_nonneg_left
    (sum_nonneg fun k _ => profit_nonneg _ _ _ _))
  refine le_trans ?_ (le_peak T.J (fun j => Z.f j - Z.S j) ht)
  change _ ≤ I * observationCount O t - I * observationCount O (q.s u.val.2 - 1) - χ*t
  linarith only [hb,mul_le_mul_of_nonneg_left ht' he.le]

end Irregular
