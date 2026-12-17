import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.MutuallySingular

open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace Lacunary

variable {A : Type*}

private def replaceWord {n : ℕ} (w : Fin n → A) (x : ℕ → A) (i : ℕ) : A :=
  if hi : i < n then w ⟨i, hi⟩ else x i

/-- All records eventually equal to some member of an event. -/
def finiteChangeSat (s : Set (ℕ → A)) : Set (ℕ → A) :=
  {x | ∃ y ∈ s, x =ᶠ[atTop] y}

private theorem sat_eq_union (s : Set (ℕ → A)) :
    finiteChangeSat s = ⋃ n : ℕ, ⋃ w : Fin n → A, replaceWord w ⁻¹' s := by
  ext x
  simp only [finiteChangeSat, mem_ofPred_eq, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨n, hn⟩ := eventually_atTop.1 hxy
    refine ⟨n, fun i => y i, ?_⟩
    have e : replaceWord (fun i : Fin n => y i) x = y := by
      funext i
      by_cases hi : i < n
      · simp [replaceWord, hi]
      · simpa [replaceWord, hi] using hn i (le_of_not_gt hi)
    rwa [e]
  · rintro ⟨n, w, hw⟩
    refine ⟨replaceWord w x, hw, eventually_atTop.2 ⟨n, ?_⟩⟩
    intro i hi
    simp [replaceWord, not_lt.mpr hi]

variable [mA : MeasurableSpace A] [Countable A]

theorem measurableSet_finiteChangeSat {s : Set (ℕ → A)} (hs : MeasurableSet s) :
    MeasurableSet (finiteChangeSat s) := by
  rw [sat_eq_union]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun w =>
    hs.preimage (measurable_pi_iff.2 fun i => ?_)
  by_cases hi : i < n
  · simpa only [replaceWord, dite_eq_left hi] using
      (measurable_const (a := w ⟨i, hi⟩) : Measurable (fun _ : ℕ → A => w ⟨i, hi⟩))
  · simpa only [replaceWord, dite_eq_right hi] using
      (measurable_pi_apply i : Measurable (fun x : ℕ → A => x i))

variable [MeasurableSingletonClass A] (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]

/-- Each prefix has positive mass. Its event is independent of the event that
replacing the prefix puts the record in a prescribed measurable set. -/
theorem finiteChangeSat_null (hp : ∀ i a, p i {a} ≠ 0) {s : Set (ℕ → A)}
    (hs : MeasurableSet s) (h0 : Measure.infinitePi p s = 0) :
    Measure.infinitePi p (finiteChangeSat s) = 0 := by
  rw [sat_eq_union]
  refine measure_iUnion_null fun n => measure_iUnion_null fun w => ?_
  let m (i : ℕ) := MeasurableSpace.comap (fun x : ℕ → A => x i) mA
  have hm : ∀ i, m i ≤ inferInstanceAs (MeasurableSpace (ℕ → A)) :=
    fun i => measurable_iff_comap_le.1 (measurable_pi_apply i)
  have hind : iIndep m (Measure.infinitePi p) :=
    iIndepFun_infinitePi (P := p) (X := fun _ a => a) (fun _ => measurable_id)
  let r : Set ℕ := ↑(Finset.range n)
  have hd : Disjoint r (Ici n) := by
    refine disjoint_left.2 fun i hi hi' => ?_
    exact (not_lt.mpr hi') (Finset.mem_range.mp hi)
  have hdis := indep_iSup_of_disjoint hm hind hd
  let t (i : ℕ) : Set A := if hi : i < n then {w ⟨i, hi⟩} else ∅
  have ht (i : ℕ) (hi : i ∈ Finset.range n) : MeasurableSet (t i) := by
    simp only [t, dite_eq_left (Finset.mem_range.mp hi)]
    exact measurableSet_singleton _
  have hc : Measure.infinitePi p (r.pi t) ≠ 0 := by
    rw [Measure.infinitePi_pi p ht]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    simp only [t, dite_eq_left (Finset.mem_range.mp hi)]
    exact hp _ _
  have hC : MeasurableSet[⨆ i ∈ r, m i] (r.pi t) := by
    rw [show r.pi t = ⋂ i ∈ r, (fun x : ℕ → A => x i) ⁻¹' t i by
      ext x; simp]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
    have hle : m i ≤ ⨆ j ∈ r, m j := le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    exact (measurable_iff_comap_le.2 hle) (ht i hi)
  have hB : Measurable[⨆ i ∈ Ici n, m i] (replaceWord w) := by
    refine (@measurable_pi_iff _ _ _ (⨆ i ∈ Ici n, m i) _ _).2 fun i => ?_
    by_cases hi : i < n
    · simp only [replaceWord, dite_eq_left hi]
      exact measurable_const
    · simp only [replaceWord, dite_eq_right hi]
      apply measurable_iff_comap_le.2
      exact le_iSup_of_le i (le_iSup_of_le (show i ∈ Ici n from le_of_not_gt hi) le_rfl)
  have hmul := (hdis.indepSet_of_measurableSet hC (hB hs)).measure_inter_eq_mul
  have hsub : r.pi t ∩ replaceWord w ⁻¹' s ⊆ s := by
    rintro x ⟨hx, hx'⟩
    have e : replaceWord w x = x := by
      funext i
      by_cases hi : i < n
      · have he : x i ∈ t i := hx i (Finset.mem_range.mpr hi)
        simpa [replaceWord, hi, t, eq_comm] using he
      · simp [replaceWord, hi]
    change replaceWord w x ∈ s at hx'
    rwa [e] at hx'
  exact (mul_eq_zero.mp (hmul.symm.trans (measure_mono_null hsub h0))).resolve_left hc

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℕ → A}

/-- Transfer under any fixed coupling, including a conditional coupling at fixed bins.
The exceptional prefix may depend on the sample. -/
theorem finiteChange_ac (hp : ∀ i a, p i {a} ≠ 0) (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ᵐ ω ∂μ, X ω =ᶠ[atTop] Y ω) (hYac : μ.map Y ≪ Measure.infinitePi p) :
    μ.map X ≪ Measure.infinitePi p := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hs0
  have ht := hYac (finiteChangeSat_null p hp hs hs0)
  rw [Measure.map_apply hY (measurableSet_finiteChangeSat hs)] at ht
  rw [Measure.map_apply hX hs]
  apply le_zero_iff.mp
  rw [← ht]
  apply measure_mono_ae
  filter_upwards [h] with ω hω
  exact fun hx => ⟨X ω, hx, hω.symm⟩

/-- A singular comparison law at fixed bins supplies a single reference-null
support whose saturation supports the true law. -/
theorem finiteChange_singular (hp : ∀ i a, p i {a} ≠ 0) (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ᵐ ω ∂μ, X ω =ᶠ[atTop] Y ω) (hYsing : μ.map Y ⟂ₘ Measure.infinitePi p) :
    μ.map X ⟂ₘ Measure.infinitePi p := by
  obtain ⟨s, hs, hs0, hY0⟩ := hYsing.symm
  apply Measure.MutuallySingular.symm
  refine ⟨finiteChangeSat s, measurableSet_finiteChangeSat hs,
    finiteChangeSat_null p hp hs hs0, ?_⟩
  rw [Measure.map_apply hY hs.compl] at hY0
  rw [Measure.map_apply hX (measurableSet_finiteChangeSat hs).compl]
  apply le_zero_iff.mp
  rw [← hY0]
  apply measure_mono_ae
  filter_upwards [h] with ω hω
  exact fun hx hy => hx ⟨Y ω, hy, hω⟩

end Lacunary
