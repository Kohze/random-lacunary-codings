import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.MutuallySingular

import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! Prefix replacement and cylinder approximation adapted from the authors'
earlier FiniteChanges, SuffixAC and CylinderLimit modules. Here no full
support is required. Only legal prefixes are used for the null-set argument. -/
open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
open scoped ENNReal symmDiff Topology
noncomputable section
namespace Irregular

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

def legal := {x : ℕ → A | ∀ i, p i {x i} ≠ 0}

omit [∀ i, IsProbabilityMeasure (p i)] in
theorem measurable_legal : MeasurableSet (legal p) := by
  have eq : legal p = ⋂ i, (fun x : ℕ → A => x i) ⁻¹' {a | p i {a} ≠ 0} := by
    ext x
    simp [legal]
  rw [eq]
  exact MeasurableSet.iInter (fun i =>
    (Set.to_countable _).measurableSet.preimage (measurable_pi_apply i))

theorem legal_sat_null {s : Set (ℕ → A)} (hlegal : s ⊆ legal p)
    (hs : MeasurableSet s) (h0 : Measure.infinitePi p s = 0) :
    Measure.infinitePi p (finiteChangeSat s) = 0 := by
  rw [sat_eq_union]
  refine measure_iUnion_null fun n => measure_iUnion_null fun w => ?_
  by_cases hp : ∀ i : Fin n, p i {w i} ≠ 0
  swap
  · push Not at hp
    obtain ⟨i,hi⟩ := hp
    have hem : replaceWord w ⁻¹' s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have hn : p i {replaceWord w x i} ≠ 0 := hlegal hx i
      simp [replaceWord, i.isLt,hi] at hn
    rw [hem, measure_empty]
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
    exact hp ⟨i, Finset.mem_range.mp hi⟩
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

omit [MeasurableSingletonClass A] in
/-- Every saturated measurable event is measurable from each suffix. -/
theorem finiteChangeSat_suffix {s : Set (ℕ → A)} (hs : MeasurableSet s) (n : ℕ) :
    ∃ t : Set (ℕ → A), MeasurableSet t ∧
      (fun (x : ℕ → A) i => x (n + i)) ⁻¹' t = finiteChangeSat s := by
  let restore (x : ℕ → A) (i : ℕ) := x (i - n)
  have hm : Measurable restore := measurable_pi_iff.mpr fun i => measurable_pi_apply (i - n)
  refine ⟨restore ⁻¹' finiteChangeSat s, (measurableSet_finiteChangeSat hs).preimage hm, ?_⟩
  ext x
  have he : restore (fun i => x (n + i)) =ᶠ[atTop] x := by
    refine eventually_atTop.mpr ⟨n, fun i hi => ?_⟩
    simp [restore, Nat.add_sub_of_le hi]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, he.symm.trans h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, he.trans h⟩

/-- Total variation in the supremum-of-events convention for probability laws.
The expression takes the positive part of each difference. The complementary
event supplies the negative part for laws of equal finite mass. -/
def eventVariation {B : Type*} [MeasurableSpace B] (Q P : Measure B) : ℝ≥0∞ :=
  ⨆ t : Set B, ⨆ _ : MeasurableSet t, Q t - P t

private lemma sym_bound {X : Type*} [MeasurableSpace X] (Q : Measure X) (s t : Set X) :
    Q s ≤ Q t + Q (t ∆ s) := by
  refine le_trans (measure_mono ?_) (measure_union_le t (t ∆ s))
  intro x hx
  by_cases h : x ∈ t
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨hx,h⟩)

/-- The discrepancy on arbitrary record events is controlled by one
uniform bound on cylinders, with no change of constant. -/
theorem cylinder_variation {A : Type*} [MeasurableSpace A] (Q P : Measure (ℕ → A))
    [IsFiniteMeasure Q] [IsFiniteMeasure P] (b : ℝ≥0∞)
    (h : ∀ t ∈ measurableCylinders (fun _ : ℕ => A), Q t ≤ P t + b) :
    eventVariation Q P ≤ b := by
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  rw [tsub_le_iff_right, add_comm]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hr : IsSetRing (measurableCylinders (fun _ : ℕ => A)) := isSetRing_measurableCylinders
  have hc : ∃ D : Set (Set (ℕ → A)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ℕ => A) ∧ (Q + P) (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _), ?_⟩
    simp
  obtain ⟨t,ht,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing hr hc
    generateFrom_measurableCylinders.symm hs (ENNReal.coe_pos.mpr hε)
  rw [Measure.add_apply] at he
  have hp := sym_bound P t s
  rw [symmDiff_comm s t] at hp
  calc
    Q s ≤ Q t + Q (t ∆ s) := sym_bound Q s t
    _ ≤ (P s + P (t ∆ s) + b) + Q (t ∆ s) :=
      add_le_add_left ((h t ht).trans (add_le_add_left hp b)) _
    _ = P s + b + (Q (t ∆ s) + P (t ∆ s)) := by ac_rfl
    _ ≤ P s + b + ε := add_le_add_right he.le _


def dropLetters (n : ℕ) (x : ℕ → A) (i : ℕ) := x (n+i)

/-- A uniform vanishing finite-cylinder error on suffixes is sufficient,
including at dates where some letters have zero reference probability. -/
theorem masked_suffix_ac (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q]
    (hq : ∀ᵐ x ∂Q, x ∈ legal p) (δ : ℕ → ℝ≥0∞)
    (hd : Tendsto δ atTop (𝓝 0))
    (hb : ∀ n, ∀ t ∈ measurableCylinders (fun _ : ℕ => A),
       (Q.map (dropLetters n)) t ≤ ((Measure.infinitePi p).map (dropLetters n)) t + δ n) :
    Q ≪ Measure.infinitePi p := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  let u := s ∩ legal p
  have hu : MeasurableSet u := hs.inter (measurable_legal p)
  have h0 := legal_sat_null p (s := u) inter_subset_right hu (measure_mono_null inter_subset_left hz)
  have hs' : s ≤ᵐ[Q] finiteChangeSat u := by
    filter_upwards [hq] with x hx hxs
    exact ⟨x, ⟨hxs,hx⟩, EventuallyEq.rfl⟩
  apply le_zero_iff.mp
  apply (measure_mono_ae hs').trans
  apply ge_of_tendsto' hd
  intro n
  have hm : Measurable (dropLetters (A := A) n) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (n+i)
  obtain ⟨t,ht,he⟩ := finiteChangeSat_suffix hu n
  change dropLetters n ⁻¹' t = finiteChangeSat u at he
  have hall := cylinder_variation _ _ _ (hb n)
  have hh : (Q.map (dropLetters n)) t - ((Measure.infinitePi p).map (dropLetters n)) t ≤ δ n := by
    apply le_trans _ hall
    exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  rw [Measure.map_apply hm ht, Measure.map_apply hm ht, he, h0, tsub_zero] at hh
  exact hh

end Irregular
