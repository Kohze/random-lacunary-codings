import ChannelOscillation
import AveragedKernel

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

/-- On the half-open fundamental domain, exactly one listed interval
    contains each phase and its index is the reported label. -/
def LabelPartition {ι : Type*} (S : Finset ι) (l r : ι → ℝ) (label : ℝ → ι) : Prop :=
  ∀ x ∈ Set.Ico (0:ℝ) 1, label x ∈ S ∧
    ∀ i ∈ S, x ∈ Set.Ico (l i) (r i) ↔ i = label x

variable {ι : Type*} {S : Finset ι} {l r : ι → ℝ} {label : ℝ → ι}

/-- The equality is pointwise, including all cut points and integer phases. -/
theorem intervalWave_label (hpart : LabelPartition S l r label) (c : ι → ℂ) :
    intervalWave S l r c = fun x => c (label (Int.fract x)) := by
  funext x
  obtain ⟨hi,h⟩ := hpart (Int.fract x) ⟨Int.fract_nonneg x,Int.fract_lt_one x⟩
  unfold intervalWave
  rw [sum_eq_single_of_mem _ hi]
  · exact Set.indicator_of_mem ((h _ hi).mpr rfl) _
  intro j hj hne
  exact Set.indicator_of_notMem (fun hx => hne ((h j hj).mp hx)) _

/-- Integrating the constant label value one recovers the total length. -/
theorem partition_length (hpart : LabelPartition S l r label)
    (hlr : ∀ i ∈ S, 0 ≤ l i ∧ l i ≤ r i ∧ r i ≤ 1) :
    ∑ i ∈ S, (r i-l i) = 1 := by
  have he := intervalWave_mean S l r (fun _ => (1:ℂ)) hlr
  rw [intervalWave_label hpart] at he
  simpa [intervalIntegral.integral_const,Complex.real_smul] using
    congrArg Complex.re he.symm

theorem label_likelihood_measurable (hpart : LabelPartition S l r label)
    (W : ι → ℝ) (p : ℝ) :
    Measurable (fun x => ((W (label (Int.fract x))/p - 1 : ℝ) : ℂ)) := by
  rw [← show intervalWave S l r (channelCenter W p) =
    (fun x => ((W (label (Int.fract x))/p - 1 : ℝ) : ℂ)) from intervalWave_label hpart _]
  exact intervalWave_measurable _ _ _ _

/-- The estimate applies directly to the centered likelihood of the
    selected row. A split interval can use the same row on both pieces. -/
theorem label_oscillation {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hr : Measurable ρ)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x ∧ ρ x ≤ M)
    (hpart : LabelPartition S l r label)
    (hlr : ∀ i ∈ S, 0 ≤ l i ∧ l i ≤ r i ∧ r i ≤ 1)
    (W : ι → ℝ) {p : ℝ} (hp : 0 < p) (havg : ∑ i ∈ S, (r i-l i)*W i = p) :
    OscillationBound a b ρ (fun x => ((W (label (Int.fract x))/p - 1 : ℝ) : ℂ))
      (modeCost (∑ i ∈ S, ‖channelCenter W p i‖ / π) M) := by
  have he := channel_oscillation ha hab hm hr hb S l r hlr
    (partition_length hpart hlr) W hp havg
  rw [intervalWave_label hpart] at he
  exact he

end Irregular
