import FiniteChanges
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Lacunary

/-- Integrating a measurable family of dominated laws preserves domination. -/
theorem mixture_ac {E B : Type*} [MeasurableSpace E] [MeasurableSpace B]
    {ν : Measure E} {P : Measure B} {K : E → Measure B}
    (hK : AEMeasurable K ν) (hac : ∀ᵐ e ∂ν, K e ≪ P) : ν.bind K ≪ P := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hs0
  rw [Measure.bind_apply hs hK]
  calc
    _ = ∫⁻ _ : E, (0 : ℝ≥0∞) ∂ν := lintegral_congr_ae (hac.mono fun _ h => h hs0)
    _ = 0 := by simp

variable {A : Type*} [MeasurableSpace A] [Countable A]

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

variable [MeasurableSingletonClass A] (p : Measure A) [IsProbabilityMeasure p]

/-- A uniform one-sided bound on suffix probabilities suffices. For probability
laws the least such bound at each time is the total variation distance. -/
theorem ac_of_suffix_bound (hp : ∀ a, p {a} ≠ 0) {Q : Measure (ℕ → A)}
    {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n (t : Set (ℕ → A)), MeasurableSet t →
      (Q.map (fun x i => x (n + i))) t ≤
      Measure.infinitePi (fun _ : ℕ => p) t + δ n) :
    Q ≪ Measure.infinitePi (fun _ : ℕ => p) := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hs0
  have h0 := finiteChangeSat_null (fun _ : ℕ => p) (fun _ => hp) hs hs0
  have hs' : s ⊆ finiteChangeSat s := fun x hx => ⟨x, hx, EventuallyEq.rfl⟩
  apply le_zero_iff.mp
  apply (measure_mono hs').trans
  apply ge_of_tendsto' hδ
  intro n
  obtain ⟨t, ht, he⟩ := finiteChangeSat_suffix hs n
  have hm : Measurable (fun (x : ℕ → A) i => x (n + i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (n + i)
  have hP : (Measure.infinitePi (fun _ : ℕ => p)).map (fun x i => x (n + i)) =
      Measure.infinitePi (fun _ : ℕ => p) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => p)
      (f := fun i => n + i) (fun _ _ h' => Nat.add_left_cancel h')
  have hn := h n t ht
  rw [Measure.map_apply hm ht, he, ← hP, Measure.map_apply hm ht, he, h0, zero_add] at hn
  exact hn

/-- Total variation in the supremum-of-events convention for probability laws.
The expression takes the positive part of each difference. The complementary
event supplies the negative part for laws of equal finite mass. -/
def eventVariation {B : Type*} [MeasurableSpace B] (Q P : Measure B) : ℝ≥0∞ :=
  ⨆ t : Set B, ⨆ _ : MeasurableSet t, Q t - P t

/-- Suffix convergence in total variation implies absolute continuity of the
entire law with respect to the full-support i.i.d. reference. -/
theorem ac_of_suffix_tv (hp : ∀ a, p {a} ≠ 0) {Q : Measure (ℕ → A)}
    (h : Tendsto (fun n : ℕ => eventVariation (Q.map (fun x i => x (n + i)))
      (Measure.infinitePi (fun _ : ℕ => p))) atTop (𝓝 0)) :
    Q ≪ Measure.infinitePi (fun _ : ℕ => p) := by
  refine ac_of_suffix_bound p hp h fun n t ht => ?_
  rw [add_comm, ← tsub_le_iff_right]
  exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

end Lacunary
