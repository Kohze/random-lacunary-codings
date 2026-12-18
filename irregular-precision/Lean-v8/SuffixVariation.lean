import MaskedAC
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
open scoped ENNReal Topology
noncomputable section
namespace Irregular

/-- A unit-mean prefix density agrees exactly with the reference law on
    events from an independent sigma-algebra. -/
private theorem prefix_agreement {Ω : Type*} {M N : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hN : N ≤ m) (hd : Indep M N P) {g : Ω → ℝ} (hg : Measurable[M] g)
    (hi : Integrable g P) (h1 : (∫ x, g x ∂P) = 1)
    {s : Set Ω} (hs : MeasurableSet[N] s) :
    (∫ x in s, g x ∂P) = P.real s := by
  have ht : MeasurableSet s := hN _ hs
  have hm : Measurable[N] (s.indicator (1 : Ω → ℝ)) := measurable_const.indicator hs
  have h : IndepFun g (s.indicator (1 : Ω → ℝ)) P :=
    indep_of_indep_of_le hd hg.comap_le hm.comap_le
  have he := h.integral_fun_mul_eq_mul_integral hi.1
    (measurable_const.indicator ht).aestronglyMeasurable
  simp only [← Set.indicator_mul_right, Pi.one_apply, mul_one, integral_indicator ht, h1,
    setIntegral_const, smul_eq_mul, one_mul] at he
  exact he

/-- The positive discrepancy on any event is bounded by the L¹ cost
    of replacing the true density by one agreeing with P there. -/
private theorem variation_cost {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : Q ≪ P) {g : Ω → ℝ} (hg : Integrable g P)
    {s : Set Ω} (he : (∫ x in s, g x ∂P) = P.real s) :
    Q s - P s ≤ eLpNorm (g - fun x => (Q.rnDeriv P x).toReal) 1 P := by
  let f := fun x => (Q.rnDeriv P x).toReal
  have hf : IntegrableOn f s P := Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q s)
  calc
    _ = ENNReal.ofReal (Q.real s - P.real s) := by
      rw [ENNReal.ofReal_sub _ measureReal_nonneg, measureReal_def, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ‖∫ x in s, (g - f) x ∂P‖ₑ := by
      rw [integral_sub' hg.integrableOn hf, he, Real.enorm_eq_ofReal_abs, abs_sub_comm]
      unfold f
      rw [Measure.setIntegral_toReal_rnDeriv h]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ x in s, ‖(g - f) x‖ₑ ∂P := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, ‖(g - f) x‖ₑ ∂P := setLIntegral_le_lintegral _ _
    _ ≤ _ := lintegral_enorm_le_eLpNorm_one

/-- Absolute continuity over a product law forces convergence in event
    variation on the entire suffix, uniformly over measurable events. -/
theorem ac_suffix_variation {A : Type*} [mA : MeasurableSpace A]
    (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q] (h : Q ≪ Measure.infinitePi p) :
    Tendsto (fun n => eventVariation (Q.map (dropLetters n))
      ((Measure.infinitePi p).map (dropLetters n))) atTop (𝓝 0) := by
  let P := Measure.infinitePi p
  let m (i : ℕ) := MeasurableSpace.comap (fun x : ℕ → A => x i) mA
  have hm : ∀ i, m i ≤ inferInstanceAs (MeasurableSpace (ℕ → A)) :=
    fun i => (measurable_pi_apply i).comap_le
  let F : Filtration (Ω := ℕ → A) ℕ MeasurableSpace.pi :=
    ⟨fun n => ⨆ i ∈ Iio n, m i,
      fun _ _ hnm => iSup₂_mono' fun i hi => ⟨i, lt_of_lt_of_le hi hnm, le_rfl⟩,
      fun _ => iSup₂_le fun i _ => hm i⟩
  have hfull : (⨆ n, F n) = inferInstanceAs (MeasurableSpace (ℕ → A)) := by
    refine le_antisymm (iSup_le F.le) ?_
    change (⨆ i, m i) ≤ _
    refine iSup_le fun i => le_iSup_of_le (i+1) ?_
    exact le_iSup₂_of_le i (show i ∈ Iio (i+1) from Nat.lt_succ_self i) le_rfl
  have hind : iIndep m P :=
    iIndepFun_infinitePi (P := p) (X := fun _ a => a) (fun _ => measurable_id)
  let f := fun x => (Q.rnDeriv P x).toReal
  have hi : Integrable f P := integrableOn_univ.mp
    (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q univ))
  have hf : StronglyMeasurable[⨆ n, F n] f := by
    rw [hfull]
    exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable
  have h1 : (∫ x, f x ∂P) = 1 := by
    unfold f P
    rw [Measure.integral_toReal_rnDeriv h, measureReal_def, measure_univ, ENNReal.toReal_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hi.tendsto_eLpNorm_condExp (ℱ := F) hf) (fun _ => zero_le) ?_
  intro n
  let N (k : ℕ) := ⨆ i ∈ Ici k, m i
  have hN : N n ≤ inferInstanceAs (MeasurableSpace (ℕ → A)) := iSup₂_le fun i _ => hm i
  have hd : Indep (F n) (N n) P :=
    indep_iSup_of_disjoint hm hind (show Disjoint (Iio n) (Ici n) from
      disjoint_left.mpr fun i hlt hge => (not_lt.mpr (show n ≤ i from hge)) hlt)
  have ht : Measurable[N n] (dropLetters (A := A) n) := by
    refine (@measurable_pi_iff _ _ _ (N n) _ _).2 fun i => measurable_iff_comap_le.mpr ?_
    exact le_iSup₂_of_le (n+i) (show n+i ∈ Ici n from Nat.le_add_right _ _) le_rfl
  have ht' : Measurable (dropLetters (A := A) n) := ht.mono hN le_rfl
  unfold eventVariation
  refine iSup_le fun s => iSup_le fun hs => ?_
  rw [Measure.map_apply ht' hs, Measure.map_apply ht' hs]
  apply variation_cost P Q h integrable_condExp
  exact prefix_agreement hN hd stronglyMeasurable_condExp.measurable integrable_condExp
    ((integral_condExp (F.le n)).trans h1) (ht hs)

end Irregular
