import MaskedAC

open MeasureTheory Filter Set
noncomputable section
namespace Irregular

variable {A B : Type*}

/-- Only the letter record may undergo finite changes. -/
def jointSat (E : Set (B × (ℕ → A))) :=
  {z : B × (ℕ → A) | z.2 ∈ finiteChangeSat {x | (z.1,x) ∈ E}}

def sideDrop (n : ℕ) (z : B × (ℕ → A)) := (z.1, dropLetters n z.2)

variable [MeasurableSpace A] [MeasurableSpace B]

theorem measurable_sideDrop (n : ℕ) : Measurable (sideDrop (A := A) (B := B) n) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (n+i)).comp measurable_snd)

variable [Countable A] {E : Set (B × (ℕ → A))}

/-- A countable union of prefix replacements establishes joint
    measurability without assumptions on the side space. -/
theorem measurable_jointSat (hE : MeasurableSet E) : MeasurableSet (jointSat E) := by
  let splice (n : ℕ) (w : Fin n → A) (x : ℕ → A) (i : ℕ) :=
    if hi : i < n then w ⟨i,hi⟩ else x i
  have hm (n : ℕ) (w : Fin n → A) : Measurable (splice n w) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i < n
    · simp only [splice, dite_eq_left hi]
      exact measurable_const
    · simp only [splice, dite_eq_right hi]
      exact measurable_pi_apply i
  have hu : jointSat E =
      ⋃ n : ℕ, ⋃ w : Fin n → A, (fun z : B × (ℕ → A) => (z.1, splice n w z.2)) ⁻¹' E := by
    ext z
    simp only [jointSat, finiteChangeSat, mem_ofPred_eq, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨n,hn⟩ := eventually_atTop.mp hxy
      refine ⟨n, fun i => y i, ?_⟩
      have he : splice n (fun i => y i) z.2 = y := by
        funext i
        by_cases hi : i < n
        · simp [splice,hi]
        · simpa [splice,hi] using hn i (le_of_not_gt hi)
      rwa [he]
    · rintro ⟨n,w,hw⟩
      refine ⟨splice n w z.2,hw,eventually_atTop.mpr ⟨n, ?_⟩⟩
      intro i hi
      simp [splice,not_lt.mpr hi]
  rw [hu]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun w =>
    hE.preimage (measurable_fst.prodMk ((hm n w).comp measurable_snd))

/-- A suffix can be extended by repeating its first letter. This needs
    no fixed value of A and leaves the side coordinate untouched. -/
theorem jointSat_suffix (hE : MeasurableSet E) (n : ℕ) :
    ∃ T : Set (B × (ℕ → A)), MeasurableSet T ∧ sideDrop n ⁻¹' T = jointSat E := by
  let restore (z : B × (ℕ → A)) := (z.1, fun i : ℕ => z.2 (i-n))
  have hm : Measurable restore := measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (i-n)).comp measurable_snd)
  refine ⟨restore ⁻¹' jointSat E, (measurable_jointSat hE).preimage hm, ?_⟩
  ext z
  have he : (restore (sideDrop n z)).2 =ᶠ[atTop] z.2 := by
    refine eventually_atTop.mpr ⟨n, fun i hi => ?_⟩
    simp [restore,sideDrop,dropLetters,Nat.add_sub_of_le hi]
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,he.symm.trans h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,he.trans h⟩

/-- Apply the legal-prefix argument on almost every section. The
    saturated event itself may contain illegal prefixes. -/
theorem jointSat_null [MeasurableSingletonClass A] (ν : Measure B) [IsProbabilityMeasure ν]
    (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (hlegal : E ⊆ {z | z.2 ∈ legal p}) (hE : MeasurableSet E)
    (hz : (ν.prod (Measure.infinitePi p)) E = 0) :
    (ν.prod (Measure.infinitePi p)) (jointSat E) = 0 := by
  apply (Measure.measure_prod_null (measurable_jointSat hE)).mpr
  filter_upwards [(Measure.measure_prod_null hE).mp hz] with b hb
  have hsec : MeasurableSet (Prod.mk b ⁻¹' E) :=
    hE.preimage (measurable_const.prodMk measurable_id)
  exact legal_sat_null p (fun x hx => hlegal (show (b,x) ∈ E from hx)) hsec hb

end Irregular
