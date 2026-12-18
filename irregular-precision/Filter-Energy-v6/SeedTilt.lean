import LatentTilt
import PairValue

open MeasureTheory Finset
noncomputable section
namespace Irregular

variable {A : Type*} [MeasurableSpace A]

/-- The conditional seed density is taken relative to Lebesgue measure. -/
def seedLaw (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (g : Scales → ℝ → ℝ) :=
  ((Measure.infinitePi p).prod (volume : Measure ℝ)).withDensity
    (fun z => ENNReal.ofReal (g z.1 z.2))

theorem seed_probability (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (g : Scales → ℝ → ℝ) (hg : Measurable (Function.uncurry g))
    (hg₀ : ∀ x u, 0 ≤ g x u)
    (hg₁ : ∀ᵐ x ∂Measure.infinitePi p, (∫ u, g x u) = 1) :
    IsProbabilityMeasure (seedLaw p g) := by
  constructor
  change Measurable (fun z : Scales × ℝ => g z.1 z.2) at hg
  rw [seedLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    lintegral_prod _ hg.ennreal_ofReal.aemeasurable]
  have he : (fun x => ∫⁻ u, ENNReal.ofReal (g x u)) =ᵐ[Measure.infinitePi p] fun _ => 1 := by
    filter_upwards [hg₁] with x hx
    have hi : Integrable (g x) := by
      by_contra h
      exact zero_ne_one ((integral_undef h).symm.trans hx)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hg₀ x)),hx,ENNReal.ofReal_one]
  rw [lintegral_congr_ae he,lintegral_const,measure_univ,mul_one]

/-- Reorder the seed coordinate behind the observed record, keeping
    its density inside the integral and controlling all sections a.e. -/
theorem seed_record (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]
    (g : Scales → ℝ → ℝ) (hg : Measurable (Function.uncurry g))
    (hg₀ : ∀ x u, 0 ≤ g x u)
    (H : (Scales × ℝ) × Letters A → ℝ)
    (hi : Integrable H ((seedLaw p g).prod (Measure.infinitePi q))) :
    Integrable (fun z : Record A × ℝ => g z.1.1 z.2 * H ((z.1.1,z.2),z.1.2))
      ((recordLaw p q).prod volume) ∧
    (∫ z, H z ∂(seedLaw p g).prod (Measure.infinitePi q)) =
      ∫ w, (∫ u, g w.1 u * H ((w.1,u),w.2)) ∂recordLaw p q := by
  let ν := ((Measure.infinitePi p).prod (volume : Measure ℝ)).prod (Measure.infinitePi q)
  change Measurable (fun z : Scales × ℝ => g z.1 z.2) at hg
  let F := fun z : (Scales × ℝ) × Letters A => g z.1.1 z.1.2 * H z
  have hm : Measurable fun z : (Scales × ℝ) × Letters A =>
      ENNReal.ofReal (g z.1.1 z.1.2) := hg.ennreal_ofReal.comp measurable_fst
  have hfin : ∀ᵐ z ∂ν, ENNReal.ofReal (g z.1.1 z.1.2) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun z : (Scales × ℝ) × Letters A =>
      (ENNReal.ofReal (g z.1.1 z.1.2)).toReal • H z) = F := by
    funext z
    rw [ENNReal.toReal_ofReal (hg₀ _ _),smul_eq_mul]
  rw [seedLaw,prod_withDensity_left hg.ennreal_ofReal,
    integrable_withDensity_iff_integrable_smul' hm hfin,he] at hi
  rw [seedLaw,prod_withDensity_left hg.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul hm hfin,he]
  have hp := swap_second (Measure.infinitePi p) (Measure.infinitePi q) (volume : Measure ℝ)
  have hj := hp.integrable_comp_of_integrable hi
  refine ⟨hj,Eq.trans ?_ (integral_prod _ hj)⟩
  exact (congrArg (fun m => ∫ z, F z ∂m) hp.map_eq.symm).trans
    (integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.1))

variable [Countable A] [MeasurableSingletonClass A]

theorem seed_tilt (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]
    (g : Scales → ℝ → ℝ) (hg : Measurable (Function.uncurry g))
    (hg₀ : ∀ x u, 0 ≤ g x u)
    (hg₁ : ∀ᵐ x ∂Measure.infinitePi p, (∫ u, g x u) = 1)
    (q' : Scales × ℝ → ℕ → Measure A) [∀ x i, IsProbabilityMeasure (q' x i)]
    (L : Scales × ℝ → ℕ → A → ℝ)
    (hl : ∀ j, Measurable (fun z : (Scales × ℝ) × A => L z.1 j z.2))
    (hn : ∀ x j a, 0 ≤ L x j a)
    (hm : ∀ x j, (∫ a, L x j a ∂q j) = 1)
    (hQ : ∀ x j, q' x j = (q j).withDensity (fun a => ENNReal.ofReal (L x j a)))
    (J : Finset ℕ) (E : Set ((Scales × ℝ) × Letters A)) (he : MeasurableSet E)
    (hd : ∀ x y y', (∀ j ∈ J, y j = y' j) → ((x,y) ∈ E ↔ (x,y') ∈ E)) :
    let H := E.indicator (fun z => ∏ j ∈ J, L z.1 j (z.2 j))
    Measurable (fun x => (Measure.infinitePi (q' x)).real {y | (x,y) ∈ E}) ∧
    Integrable (fun x => (Measure.infinitePi (q' x)).real {y | (x,y) ∈ E}) (seedLaw p g) ∧
    Integrable (fun w => ∫ u, g w.1 u * H ((w.1,u),w.2)) (recordLaw p q) ∧
    (∫ x, (Measure.infinitePi (q' x)).real {y | (x,y) ∈ E} ∂seedLaw p g) =
      ∫ w, (∫ u, g w.1 u * H ((w.1,u),w.2)) ∂recordLaw p q := by
  intro H
  let _ := seed_probability p g hg hg₀ hg₁
  obtain ⟨ha,hb,hc,h⟩ := latent_tilt (seedLaw p g) q q' L hl hn hm hQ J E he hd
  obtain ⟨hi,ht⟩ := seed_record p q g hg hg₀ H (hc.indicator he)
  rw [← integral_indicator he] at h
  exact ⟨ha,hb,hi.integral_prod_left,h.trans ht⟩

end Irregular
