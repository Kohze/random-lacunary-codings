import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne

open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace Lacunary

variable {B : Type*} [mB : MeasurableSpace B]

/-- A measurable event invariant under finite changes belongs to the tail
σ-field. To remove an initial block, fill it with the first retained letter. -/
theorem invariant_mem_tail {s : Set (ℕ → B)} (hs : MeasurableSet s)
    (hinv : ∀ u v : ℕ → B, u =ᶠ[atTop] v → (u ∈ s ↔ v ∈ s)) :
    MeasurableSet[limsup (fun i : ℕ =>
      MeasurableSpace.comap (fun u : ℕ → B => u i) mB) atTop] s := by
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  let m (i : ℕ) := MeasurableSpace.comap (fun u : ℕ → B => u i) mB
  let f (u : ℕ → B) (i : ℕ) := u (max i n)
  have he : f ⁻¹' s = s := by
    ext x
    apply hinv
    refine eventually_atTop.mpr ⟨n, fun i hi => ?_⟩
    simp [f, max_eq_left hi]
  have hm : Measurable[⨆ i ≥ n, m i] f := by
    refine (@measurable_pi_iff _ _ _ (⨆ i ≥ n, m i) _ _).mpr fun i => ?_
    apply measurable_iff_comap_le.mpr
    exact le_iSup_of_le (max i n) (le_iSup_of_le (le_max_right i n) le_rfl)
  rw [← he]
  exact hm hs


/-- The converse identifies the preceding formulation with the usual tail
σ-field without completing the ambient measure. -/
theorem mem_tail_iff_invariant {s : Set (ℕ → B)} :
    MeasurableSet[limsup (fun i : ℕ =>
      MeasurableSpace.comap (fun u : ℕ → B => u i) mB) atTop] s ↔
      MeasurableSet s ∧ ∀ u v : ℕ → B, u =ᶠ[atTop] v → (u ∈ s ↔ v ∈ s) := by
  refine ⟨fun h => ?_, fun h => invariant_mem_tail h.1 h.2⟩
  let m (i : ℕ) := MeasurableSpace.comap (fun u : ℕ → B => u i) mB
  have hm : ∀ i, m i ≤ inferInstanceAs (MeasurableSpace (ℕ → B)) :=
    fun i => measurable_iff_comap_le.1 (measurable_pi_apply i)
  refine ⟨(limsup_le_iSup.trans (iSup_le hm)) s h, ?_⟩
  intro u v huv
  obtain ⟨n, hn⟩ := eventually_atTop.mp huv
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf] at h
  let f (x : ℕ → B) (i : ℕ) := x (max i n)
  have he : f u = f v := funext fun i => hn _ (le_max_right i n)
  have hle : (⨆ i ≥ n, m i) ≤ MeasurableSpace.comap f inferInstance := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    intro r hr
    obtain ⟨t, ht, rfl⟩ := hr
    refine ⟨(fun x : ℕ → B => x i) ⁻¹' t, (measurable_pi_apply i) ht, ?_⟩
    ext x
    simp [f, max_eq_left hi]
  obtain ⟨t, _, ht⟩ := hle s (h n)
  rw [← ht, mem_preimage, mem_preimage, he]

variable (p : ℕ → Measure B) [∀ i, IsProbabilityMeasure (p i)]

/-- Kolmogorov's zero-one law for invariant events on a product. -/
theorem invariant_zero_one {s : Set (ℕ → B)} (hs : MeasurableSet s)
    (hinv : ∀ u v : ℕ → B, u =ᶠ[atTop] v → (u ∈ s ↔ v ∈ s)) :
    Measure.infinitePi p s = 0 ∨ Measure.infinitePi p s = 1 := by
  let m (i : ℕ) := MeasurableSpace.comap (fun x : ℕ → B => x i) mB
  have hm : ∀ i, m i ≤ inferInstanceAs (MeasurableSpace (ℕ → B)) :=
    fun i => measurable_iff_comap_le.1 (measurable_pi_apply i)
  have hind : iIndep m (Measure.infinitePi p) :=
    iIndepFun_infinitePi (P := p) (X := fun _ b => b) (fun _ => measurable_id)
  exact measure_zero_or_one_of_measurableSet_limsup_atTop hm hind (invariant_mem_tail hs hinv)

variable {D : Type*} [MeasurableSpace D]

/-- An event with tail sections agrees almost surely with a measurable
event of the first factor, even under a dominated joint law. -/
theorem tail_sections_factor {ρ : Measure (D × (ℕ → B))} {ν : Measure D}
    (hac : ρ ≪ ν.prod (Measure.infinitePi p)) {s : Set (D × (ℕ → B))}
    (hs : MeasurableSet s)
    (hinv : ∀ᵐ z ∂ν, ∀ u v : ℕ → B, u =ᶠ[atTop] v → ((z, u) ∈ s ↔ (z, v) ∈ s)) :
    ∃ t : Set D, MeasurableSet t ∧ ∀ᵐ x ∂ρ, x ∈ s ↔ x.1 ∈ t := by
  let P := Measure.infinitePi p
  let F (z : D) := Prod.mk z ⁻¹' s
  let t := {z | P (F z) = 1}
  have ht : MeasurableSet t :=
    (measurable_measure_prodMk_left (ν := P) hs) (measurableSet_singleton 1)
  refine ⟨t, ht, hac.ae_le ?_⟩
  apply (Measure.ae_prod_iff_ae_ae (MeasurableSet.iff hs (ht.preimage measurable_fst))).mpr
  filter_upwards [hinv] with z hz
  have hm : MeasurableSet (F z) := hs.preimage measurable_prodMk_left
  rcases invariant_zero_one p hm hz with h0 | h1
  · have hn : z ∉ t := fun ht' => zero_ne_one (h0.symm.trans ht')
    have hne : ∀ᵐ u ∂P, u ∉ F z := by
      rw [ae_iff]
      simpa using h0
    filter_upwards [hne] with u hu
    exact iff_of_false hu hn
  · have hy : ∀ᵐ u ∂P, u ∈ F z := by
      rw [ae_iff]
      change P (F z)ᶜ = 0
      change P (F z) = 1 at h1
      rw [measure_compl hm (measure_ne_top P _), measure_univ, h1, tsub_self]
    filter_upwards [hy] with u hu
    exact iff_of_true hu h1

/-- For a code preserving eventual equality of the noise at fixed parameter,
every invariant event of the actual record is measurable modulo null sets
from the parameter. It is enough for the code to hold eventually. -/
theorem tail_of_eventual_code {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {Z : Ω → D} {U : Ω → ℕ → B} {Y : Ω → ℕ → A}
    (hZ : Measurable Z) (hU : Measurable U)
    (hac : μ.map (fun ω => (Z ω, U ω)) ≪ (μ.map Z).prod (Measure.infinitePi p))
    {Φ : D → (ℕ → B) → (ℕ → A)} (hΦ : Measurable (Function.uncurry Φ))
    (hfinite : ∀ᵐ z ∂μ.map Z, ∀ u v : ℕ → B, u =ᶠ[atTop] v → Φ z u =ᶠ[atTop] Φ z v)
    (hY : ∀ᵐ ω ∂μ, Y ω =ᶠ[atTop] Φ (Z ω) (U ω))
    {T : Set (ℕ → A)} (hT : MeasurableSet T)
    (hinv : ∀ x y : ℕ → A, x =ᶠ[atTop] y → (x ∈ T ↔ y ∈ T)) :
    ∃ t : Set D, MeasurableSet t ∧ ∀ᵐ ω ∂μ, Y ω ∈ T ↔ Z ω ∈ t := by
  obtain ⟨t, ht, he⟩ := tail_sections_factor p hac (hT.preimage hΦ)
    (hfinite.mono fun z hz u v huv => hinv _ _ (hz u v huv))
  refine ⟨t, ht, ?_⟩
  filter_upwards [hY, ae_of_ae_map (hZ.prodMk hU).aemeasurable he] with ω hω hω'
  exact (hinv _ _ hω).trans hω'

/-- The subcritical implication of domination for measurable tail events. -/
theorem ac_invariant_zero_one {Q : Measure (ℕ → B)} [IsProbabilityMeasure Q]
    (hac : Q ≪ Measure.infinitePi p) {s : Set (ℕ → B)} (hs : MeasurableSet s)
    (hinv : ∀ u v : ℕ → B, u =ᶠ[atTop] v → (u ∈ s ↔ v ∈ s)) :
    Q s = 0 ∨ Q s = 1 := by
  rcases invariant_zero_one p hs hinv with h0 | h1
  · exact Or.inl (hac h0)
  · right
    have hc : Measure.infinitePi p sᶜ = 0 := by
      rw [measure_compl hs (measure_ne_top _ _), measure_univ, h1, tsub_self]
    have he := measure_compl (μ := Q) hs.compl (measure_ne_top _ _)
    rwa [compl_compl, measure_univ, hac hc, tsub_zero] at he

end Lacunary
