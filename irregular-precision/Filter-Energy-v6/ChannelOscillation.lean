import PeriodicEnergy
import ChannelStep

open MeasureTheory Real Finset Filter Set
noncomputable section
namespace Irregular

/-- A uniform bound over the supported input and the translation parameter.
    The coefficient cost depends on the channel and the multiplier density bound. -/
def OscillationBound (a b : ℝ) (ρ : ℝ → ℝ) (h : ℝ → ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (L s : ℝ) (F : ℝ → ℂ), Measurable F → Integrable (fun u => ‖F u‖^2) →
    (∀ u, u ∉ Icc (-L) L → F u = 0) →
    (∀ x : ℝ, 0 < x → Integrable (logSignal F h s x)) ∧
    IntegrableOn (fun x => ρ x * ‖∫ u, logSignal F h s x u‖^2) (Set.Ioc a b) ∧
    (∫ x in Set.Ioc a b, ρ x * ‖∫ u, logSignal F h s x u‖^2) ≤
      C * exp L * exp (-s) * ∫ u, ‖F u‖^2

def modeCost (D M : ℝ) := (∑' i : ℤ, decayWeight D i)^2 * M

theorem periodic_oscillation {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hr : Measurable ρ)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x ∧ ρ x ≤ M)
    {h : ℝ → ℂ} (hp : Function.Periodic h 1)
    (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 1))) (hz : unitCoeff h 0 = 0)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ i : ℤ, i ≠ 0 → ‖unitCoeff h i‖ ≤ D / |(i:ℝ)|) :
    OscillationBound a b ρ h (modeCost D M) := by
  refine ⟨mul_nonneg (sq_nonneg _) hm,?_⟩
  intro L s F hF hi hs
  obtain ⟨hf,he,hb'⟩ := log_input_energy L hF hi
    (fun u hu => hs u (fun h => hu.not_ge h.1))
  have hsup (x : ℝ) : (Set.Iic L).indicator (logSignal F h s x) = logSignal F h s x := by
    ext u
    by_cases hu : u ∈ Iic L
    · exact Set.indicator_of_mem hu _
    rw [Set.indicator_of_notMem hu]
    simp [logSignal,hs u (fun h => hu h.2)]
  have eq (x : ℝ) : response (exp L) (logInput F) h s x = ∫ u, logSignal F h s x u := by
    rw [log_response,← hsup x,integral_indicator measurableSet_Iic]
    rfl
  have ht := periodic_energy (exp_pos L) hf ha hab hm hr hb hp hh hz hD hd s
  simp only [eq,he] at ht
  refine ⟨fun x hx => ?_,ht.1,?_⟩
  · rw [← hsup x,integrable_indicator_iff measurableSet_Iic]
    exact log_signal_int hf hp hh s hx
  apply (ht.2.trans (mul_le_mul_of_nonneg_left hb'
    (mul_nonneg (sq_nonneg _) (mul_nonneg hm (exp_pos _).le)))).trans_eq
  unfold modeCost
  ring

/-- A centered finite channel on half-open phase intervals. For an
    interval wrapping around zero one can list the two pieces separately. -/
theorem channel_oscillation {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hr : Measurable ρ)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x ∧ ρ x ≤ M)
    {ι : Type*} (S : Finset ι) (l r : ι → ℝ)
    (hlr : ∀ i ∈ S, 0 ≤ l i ∧ l i ≤ r i ∧ r i ≤ 1)
    (hlen : ∑ i ∈ S, (r i-l i) = 1)
    (W : ι → ℝ) {p : ℝ} (hp : 0 < p) (havg : ∑ i ∈ S, (r i-l i)*W i = p) :
    OscillationBound a b ρ (intervalWave S l r (channelCenter W p))
      (modeCost (∑ i ∈ S, ‖channelCenter W p i‖ / π) M) := by
  have he := intervalWave_eq S l r (channelCenter W p)
  exact periodic_oscillation ha hab hm hr hb (intervalWave_periodic _ _ _ _)
    (step_memLp _ _ _ _ he) (step_fourier_zero (centered_mean S l r hlr hlen W hp havg))
    (sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) pi_pos.le)
    (step_fourier_estimate S l r _ hlr he)

end Irregular
