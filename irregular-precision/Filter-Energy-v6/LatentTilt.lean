import LetterTilt

open MeasureTheory Finset
noncomputable section
namespace Irregular

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A]

theorem latent_likelihood (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]
    (L : Ω → ℕ → A → ℝ)
    (hl : ∀ j, Measurable (fun z : Ω × A => L z.1 j z.2))
    (hn : ∀ x j a, 0 ≤ L x j a) (hm : ∀ x j, (∫ a, L x j a ∂q j) = 1)
    (J : Finset ℕ) :
    Measurable (fun z : Ω × Letters A => ∏ j ∈ J, L z.1 j (z.2 j)) ∧
    Integrable (fun z : Ω × Letters A => ∏ j ∈ J, L z.1 j (z.2 j))
      (μ.prod (Measure.infinitePi q)) := by
  let P := Measure.infinitePi q
  let H := fun z : Ω × Letters A => ∏ j ∈ J, L z.1 j (z.2 j)
  have hH : Measurable H := Finset.measurable_fun_prod J fun i _ =>
    (hl i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hi (x j) : Integrable (L x j) (q j) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (hm x j))
  have hp (x) := test_likelihood q J (L x) (fun j _ => hn x j) (fun j _ => hi x j)
    (fun j _ => (hm x j).le)
  refine ⟨hH,(integrable_prod_iff hH.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x =>
    (hp x).2.1,?_⟩⟩
  change Integrable (fun x => ∫ y, ‖H (x,y)‖ ∂P) μ
  refine (integrable_const (1:ℝ)).mono'
    (hH.stronglyMeasurable.norm.integral_prod_right' (ν:=P)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have he (y) : ‖H (x,y)‖ = H (x,y) := abs_of_nonneg ((hp x).1 y)
  simp only [he]
  exact (hp x).2.2

/-- The conditional product law may depend on the latent point.
    A finite-coordinate test has a measurable section probability
    because it equals a reference integral of the joint likelihood. -/
theorem latent_tilt (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]
    (q' : Ω → ℕ → Measure A) [∀ x i, IsProbabilityMeasure (q' x i)]
    (L : Ω → ℕ → A → ℝ)
    (hl : ∀ j, Measurable (fun z : Ω × A => L z.1 j z.2))
    (hn : ∀ x j a, 0 ≤ L x j a)
    (hm : ∀ x j, (∫ a, L x j a ∂q j) = 1)
    (hQ : ∀ x j, q' x j = (q j).withDensity (fun a => ENNReal.ofReal (L x j a)))
    (J : Finset ℕ) (E : Set (Ω × Letters A)) (he : MeasurableSet E)
    (hd : ∀ x y y', (∀ j ∈ J, y j = y' j) → ((x,y) ∈ E ↔ (x,y') ∈ E)) :
    Measurable (fun x => (Measure.infinitePi (q' x)).real {y | (x,y) ∈ E}) ∧
    Integrable (fun x => (Measure.infinitePi (q' x)).real {y | (x,y) ∈ E}) μ ∧
    Integrable (fun z : Ω × Letters A => ∏ j ∈ J, L z.1 j (z.2 j))
      (μ.prod (Measure.infinitePi q)) ∧
    (∫ x, (Measure.infinitePi (q' x)).real {y | (x,y) ∈ E} ∂μ) =
      ∫ z in E, ∏ j ∈ J, L z.1 j (z.2 j) ∂μ.prod (Measure.infinitePi q) := by
  let P := Measure.infinitePi q
  let H := fun z : Ω × Letters A => ∏ j ∈ J, L z.1 j (z.2 j)
  obtain ⟨hH,hi⟩ := latent_likelihood μ q L hl hn hm J
  have hs : (fun x => (Measure.infinitePi (q' x)).real {y | (x,y) ∈ E}) =
      fun x => ∫ y, E.indicator H (x,y) ∂P := by
    funext x
    have hx : MeasurableSet {y | (x,y) ∈ E} := he.preimage measurable_prodMk_left
    refine (letter_tilt q (q' x) (L x) (hn x) (hm x) (hQ x) J _ hx (hd x)).trans ?_
    rw [← integral_indicator hx]
    rfl
  rw [hs]
  refine ⟨((hH.indicator he).stronglyMeasurable.integral_prod_right' (ν:=P)).measurable,
    (hi.indicator he).integral_prod_left,hi,?_⟩
  rw [← integral_indicator he]
  exact (integral_prod _ (hi.indicator he)).symm

end Irregular
