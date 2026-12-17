import TailDecoder
import WindowBounds
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace Lacunary

/-- At each epoch the early tests require accuracy for all good
windows. The late test requires a crossing for at least one such window.
The first index of early records the accuracy requirement. -/
structure CandidateTests (A : Type*) [MeasurableSpace A] where
  early : ℕ → ℕ → Set ((ℕ → A) × ℝ)
  late : ℕ → Set ((ℕ → A) × ℝ)
  me : ∀ n i, MeasurableSet (early n i)
  ml : ∀ i, MeasurableSet (late i)
  forget : ∀ n i (x y : ℕ → A), (∀ k ≥ i, x k = y k) → ∀ z,
    ((x,z) ∈ early n i ↔ (y,z) ∈ early n i) ∧ ((x,z) ∈ late i ↔ (y,z) ∈ late i)

variable {A : Type*} [MeasurableSpace A] (T : CandidateTests A)

def passingSet : Set ((ℕ → A) × ℝ) :=
  (⋂ n, liminf (T.early n) atTop) ∩ limsup T.late atTop

theorem passing_borel : MeasurableSet (passingSet T) :=
  (MeasurableSet.iInter (fun n => MeasurableSet.measurableSet_liminf (T.me n))).inter
    (MeasurableSet.measurableSet_limsup T.ml)

theorem passing_invariant (x y : ℕ → A) (he : x =ᶠ[atTop] y) (z : ℝ) :
    (x,z) ∈ passingSet T ↔ (y,z) ∈ passingSet T := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  simp only [passingSet, mem_inter_iff, mem_iInter, mem_liminf_iff_eventually_mem,
    mem_limsup_iff_frequently_mem]
  constructor
  · rintro ⟨h,h'⟩
    constructor
    · intro n
      filter_upwards [h n,eventually_ge_atTop N] with i hi hn
      exact (T.forget n i x y (fun k hk => hN k (hn.trans hk)) z).1.mp hi
    · refine (h'.and_eventually (eventually_ge_atTop N)).mono ?_
      exact fun i hi => (T.forget 0 i x y (fun k hk => hN k (hi.2.trans hk)) z).2.mp hi.1
  · rintro ⟨h,h'⟩
    constructor
    · intro n
      filter_upwards [h n,eventually_ge_atTop N] with i hi hn
      exact (T.forget n i x y (fun k hk => hN k (hn.trans hk)) z).1.mpr hi
    · refine (h'.and_eventually (eventually_ge_atTop N)).mono ?_
      exact fun i hi => (T.forget 0 i x y (fun k hk => hN k (hi.2.trans hk)) z).2.mpr hi.1

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Every wrong candidate eventually fails either the late test or
some fixed precision of the early test whenever it crosses. -/
theorem recovery_from_two_tests (Y : Ω → ℕ → A) (Z : Ω → ℝ) (a : A)
    (hY : Measurable Y) (hZ : Measurable Z)
    (he : ∀ᵐ ω ∂μ, ∀ n, ∀ᶠ i in atTop, (Y ω,Z ω) ∈ T.early n i)
    (hl : ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, (Y ω,Z ω) ∈ T.late i)
    (hx : ∀ᵐ ω ∂μ, ∀ z, z ≠ Z ω → ∃ n, ∀ᶠ i in atTop,
      (Y ω,z) ∈ T.late i → (Y ω,z) ∉ T.early n i) :
    ∃ f : (ℕ → A) → ℝ, Measurable f ∧
      (∀ y y', y =ᶠ[atTop] y' → f y = f y') ∧ ∀ᵐ ω ∂μ, f (Y ω) = Z ω := by
  apply tail_decoder μ Y Z a hY hZ (passingSet T) (passing_borel T) (passing_invariant T)
  filter_upwards [he,hl,hx] with ω hw ho hr
  intro z
  simp only [passingSet, mem_inter_iff, mem_iInter, mem_liminf_iff_eventually_mem,
    mem_limsup_iff_frequently_mem]
  constructor
  · rintro ⟨hall,hfreq⟩
    by_contra hn
    obtain ⟨n,hbad⟩ := hr z hn
    obtain ⟨i,hi,hu,hv⟩ := (hfreq.and_eventually (hbad.and (hall n))).exists
    exact hu hi hv
  · rintro rfl
    exact ⟨hw,ho⟩

omit [IsProbabilityMeasure μ] in
/-- Observable reference tests may be larger than the projection of
the Borel relation. The reference cost is charged only once per epoch. -/
theorem singular_candidate_record (P : Measure (ℕ → A)) [IsProbabilityMeasure P]
    (Y : Ω → ℕ → A) (Z : Ω → ℝ) (hY : Measurable Y)
    (hl : ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, (Y ω,Z ω) ∈ T.late i)
    (F : ℕ → Set (ℕ → A)) (hm : ∀ i, MeasurableSet (F i))
    (hf : ∀ i y z, (y,z) ∈ T.late i → y ∈ F i)
    (hs : Summable (fun i => P.real (F i))) :
    μ.map Y ⟂ₘ P := by
  apply singular_from_tests P (μ.map Y) F hs
  have hh : MeasurableSet {y | ∃ᶠ i in atTop, y ∈ F i} := by
    rw [show {y | ∃ᶠ i in atTop, y ∈ F i} = limsup F atTop from
      Set.ext fun _ => mem_limsup_iff_frequently_mem.symm]
    exact MeasurableSet.measurableSet_limsup hm
  apply (ae_map_iff hY.aemeasurable hh).mpr
  filter_upwards [hl] with ω hw using hw.mono (fun i hi => hf i _ _ hi)

end Lacunary
