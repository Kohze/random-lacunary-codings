import PrefixCancel
open MeasureTheory
noncomputable section
namespace Irregular

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Average the current multiplier and the successor reset under the
    original independent stream. Two coordinate replacements are used
    so the test can depend on every other entry. -/
theorem double_refresh (p : ℕ → Measure B) [∀ i, IsProbabilityMeasure (p i)]
    (j k : ℕ) {f : (ℕ → B) → ℝ}
    (hf : Integrable f (Measure.infinitePi p)) :
    (∫ x, f x ∂Measure.infinitePi p) =
      ∫ x, ∫ b, ∫ a, f (Function.update (Function.update x k b) j a)
        ∂p j ∂p k ∂Measure.infinitePi p := by
  rw [(resample_integral p j hf).2]
  exact (resample_integral p k
    ((resample_letter p j).integrable_comp_of_integrable hf).integral_prod_left).2

theorem refresh_right {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (p : ℕ → Measure B) [∀ i, IsProbabilityMeasure (p i)] (j : ℕ)
    {f : Ω × (ℕ → B) → ℝ} (hf : Integrable f (μ.prod (Measure.infinitePi p))) :
    Integrable (fun w : Ω × (ℕ → B) => ∫ a, f (w.1, Function.update w.2 j a) ∂p j)
        (μ.prod (Measure.infinitePi p)) ∧
    (∫ w, f w ∂μ.prod (Measure.infinitePi p)) =
      ∫ w, ∫ a, f (w.1, Function.update w.2 j a) ∂p j ∂μ.prod (Measure.infinitePi p) := by
  have hp := ((MeasurePreserving.id μ).prod (resample_letter p j)).comp
    (measurePreserving_prodAssoc μ (Measure.infinitePi p) (p j))
  have hi := hp.integrable_comp_of_integrable hf
  refine ⟨hi.integral_prod_left,?_⟩
  refine Eq.trans ?_ (integral_prod _ hi)
  exact (congrArg (fun ν => ∫ x, f x ∂ν) hp.map_eq.symm).trans
    (integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hf.1))

/-- Integrate the real coordinate first. Refresh the independent current
    letter and the two designated multipliers. In the application j < k.
    Integrability is required for all uses of Fubini. -/
theorem triple_refresh (p : ℕ → Measure B) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]
    (j k : ℕ) {f : ((ℕ → B) × ℝ) × (ℕ → A) → ℝ}
    (hf : Integrable f (((Measure.infinitePi p).prod volume).prod (Measure.infinitePi q))) :
    (∫ w, f w ∂(((Measure.infinitePi p).prod volume).prod (Measure.infinitePi q))) =
      ∫ x, ∫ y, ∫ c, ∫ b, ∫ a, ∫ z, f ((Function.update (Function.update x k b) j a,z),
        Function.update y j c) ∂volume ∂p j ∂p k ∂q j ∂Measure.infinitePi q
          ∂Measure.infinitePi p := by
  let P := Measure.infinitePi p
  let Q := Measure.infinitePi q
  let g := fun v : (ℕ → A) × (ℕ → B) => ∫ z, f ((v.2,z),v.1)
  have hi : Integrable g (Q.prod P) :=
    ((measurePreserving_prodAssoc Q P (volume : Measure ℝ)).integrable_comp_of_integrable
      hf.swap).integral_prod_left
  have he : (∫ w, f w ∂(P.prod volume).prod Q) = ∫ v, g v ∂Q.prod P := by
    rw [integral_prod_symm _ hf,integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards [hf.prod_left_ae] with y hy
    exact integral_prod _ hy
  obtain ⟨h₁,e₁⟩ := refresh_right Q p j hi
  obtain ⟨h₂,e₂⟩ := refresh_right Q p k h₁
  obtain ⟨h₃,e₃⟩ := refresh_right P q j h₂.swap
  refine he.trans (e₁.trans (e₂.trans ?_))
  refine Eq.trans ?_ (e₃.trans (integral_prod _ h₃))
  exact (integral_prod_swap _).symm

end Irregular
