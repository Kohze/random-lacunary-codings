import StreamBlock

open MeasureTheory Real
noncomputable section
namespace Irregular

/-- A bounded test function in the true multiplier bin. The statement
    includes zero-probability bins. -/
theorem posterior_bin {a b : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hp : Measurable ψ) (hi : Integrable ψ) (hn : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, x ∉ Set.Icc a b → ψ x = 0)
    {B : Set ℝ} (hb : MeasurableSet B) {φ : ℝ → ℝ}
    (hm : Measurable φ) {C : ℝ} (hc : ∀ u, |φ u| ≤ C) :
    let q := ∫ x in B, ψ x
    let K := binDensity volume (logDensity ψ) (exp ⁻¹' B)
    Integrable (fun u => φ u * K u) ∧
    IntegrableOn (fun x => φ (log x) * ψ x) B ∧
    (∫ x in B, φ (log x) * ψ x) = q * ∫ u, φ u * K u := by
  intro q K
  let F := fun x => φ (log x) * ψ x
  have hbounded (f g : ℝ → ℝ) (h : Measurable f) (hf : ∀ x, |f x| ≤ C)
      (hg : Integrable g) : Integrable (fun x => f x * g x) := by
    apply (hg.norm.const_mul C).mono' (h.aestronglyMeasurable.mul hg.1)
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)
  have hF : Integrable F := hbounded _ _ (hm.comp Real.measurable_log) (fun x => hc _) hi
  have hkg := bin_density_mass volume (logDensity_measurable hp) (logDensity_integrable hi)
    (fun u => mul_nonneg (exp_pos _).le (hn _)) (hb.preimage Real.measurable_exp)
  refine ⟨hbounded _ _ hm hc hkg.2.2.1,hF.integrableOn,?_⟩
  by_cases hq : q = 0
  · rw [hq,zero_mul]
    have he := (integral_eq_zero_iff_of_nonneg hn hi.integrableOn).mp hq
    exact integral_eq_zero_of_ae (he.mono fun x hx => by simp [hx])
  have he := log_bin_mass (ρ:=F) (b:=b) ha (fun x hx => by simp [F,hs x hx]) hb
  change (∫ x in B, F x) = _
  rw [← he,← integral_indicator (hb.preimage Real.measurable_exp),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold K binDensity
  rw [log_bin_mass ha hs hb]
  by_cases h : u ∈ exp ⁻¹' B
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    change exp u * (φ (log (exp u)) * ψ (exp u)) = q * (φ u * (logDensity ψ u / q))
    rw [Real.log_exp]
    unfold logDensity
    field_simp
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,zero_div,mul_zero,mul_zero]

variable {A : Type*} [MeasurableSpace A]

def spliceWord (s : ℕ) (z : (ℕ → A) × (ℕ → A)) (i : ℕ) :=
  if i < s then z.1 i else z.2 i

theorem splice_preserves (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] (s : ℕ) :
    MeasurePreserving (spliceWord s) ((Measure.infinitePi q).prod (Measure.infinitePi q))
      (Measure.infinitePi q) := by
  have h : Measurable (spliceWord (A:=A) s) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < s
    · simpa [spliceWord,hi,Function.comp_def] using (measurable_pi_apply i (X:=fun _ : ℕ => A)).comp
        (measurable_fst (β:=ℕ → A))
    simpa [spliceWord,hi,Function.comp_def] using (measurable_pi_apply i (X:=fun _ : ℕ => A)).comp
      (measurable_snd (α:=ℕ → A))
  refine ⟨h,Measure.eq_infinitePi q ?_⟩
  intro I T ht
  rw [Measure.map_apply h (MeasurableSet.pi I.countable_toSet (fun i _ => ht i))]
  have he : spliceWord s ⁻¹' Set.pi (↑I) T =
      (Set.pi (↑(I.filter fun i => i < s)) T) ×ˢ (Set.pi (↑(I.filter fun i => ¬ i < s)) T) := by
    ext z
    change (∀ i ∈ I, spliceWord s z i ∈ T i) ↔
      (∀ i ∈ I.filter (fun i => i < s), z.1 i ∈ T i) ∧
      (∀ i ∈ I.filter (fun i => ¬ i < s), z.2 i ∈ T i)
    simp only [Finset.mem_filter]
    constructor
    · intro hu
      constructor
      · rintro i ⟨hi,h'⟩
        simpa [spliceWord,h'] using hu i hi
      rintro i ⟨hi,h'⟩
      simpa [spliceWord,h'] using hu i hi
    rintro ⟨h₁,h₂⟩ i hi
    by_cases h' : i < s
    · simpa [spliceWord,h'] using h₁ i ⟨hi,h'⟩
    simpa [spliceWord,h'] using h₂ i ⟨hi,h'⟩
  rw [he,Measure.prod_prod,Measure.infinitePi_pi q (fun i _ => ht i),
    Measure.infinitePi_pi q (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not _ _ _

/-- F already integrates the non-letter variables. The hypotheses concern
    the experiment with a frozen past and an independent reference suffix. -/
theorem integrate_history (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] (s : ℕ)
    {F E : (ℕ → A) → ℝ} {C : ℝ} (hf : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (he : Integrable E (Measure.infinitePi q))
    (hi : ∀ᵐ x ∂Measure.infinitePi q,
      Integrable (fun y => F (spliceWord s (x,y))) (Measure.infinitePi q) ∧
      (∫ y, F (spliceWord s (x,y)) ∂Measure.infinitePi q) ≤ C * E x) :
    Integrable F (Measure.infinitePi q) ∧
      (∫ x, F x ∂Measure.infinitePi q) ≤ C * ∫ x, E x ∂Measure.infinitePi q := by
  let Q := Measure.infinitePi q
  have hp := splice_preserves q s
  let H := F ∘ spliceWord s
  have hm : Measurable H := hf.comp hp.measurable
  have h₁ : Integrable (fun x => ∫ y, H (x,y) ∂Q) Q := by
    refine (he.const_mul C).mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun y =>
      show 0 ≤ H (x,y) from hn _))]
    exact hx.2
  have h₂ : Integrable H (Q.prod Q) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hi.mono fun _ h => h.1,?_⟩
    have heq (v) : ‖H v‖ = H v := abs_of_nonneg (hn _)
    change Integrable (fun x => ∫ y, ‖H (x,y)‖ ∂Q) Q
    simp only [heq]
    exact h₁
  have ht : Integrable F (Measure.map (spliceWord s) (Q.prod Q)) :=
    (integrable_map_measure hf.aestronglyMeasurable hp.measurable.aemeasurable).mpr h₂
  rw [hp.map_eq] at ht
  refine ⟨ht,?_⟩
  have h₃ : (∫ x, F x ∂Q) = ∫ z, H z ∂Q.prod Q :=
    (congrArg (fun ν => ∫ x, F x ∂ν) hp.map_eq.symm).trans
      (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable)
  rw [h₃,integral_prod _ h₂,← integral_const_mul]
  exact integral_mono_ae h₁ (he.const_mul C) (hi.mono fun _ h => h.2)

end Irregular
#print axioms Irregular.posterior_bin
#print axioms Irregular.splice_preserves
#print axioms Irregular.integrate_history
