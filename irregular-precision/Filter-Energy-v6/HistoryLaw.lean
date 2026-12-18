import ReportsStep
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

def coord : ℕ → Scales → ℝ → ℝ
  | 0 => fun _ u => u
  | i+1 => fun x u => coord i x u + log (x (d.n i+1))

theorem coord_measurable (i : ℕ) : Measurable (Function.uncurry (d.coord i)) := by
  induction i with
  | zero => exact measurable_snd
  | succ i ih =>
    exact ih.add (Real.measurable_log.comp ((measurable_pi_apply (d.n i+1)).comp measurable_fst))

def trail (r : ℕ → ℤ) (i : ℕ) (w : Record A) (u : ℝ) :=
  ∏ j ∈ range i, d.selected r j w (d.coord j w.1 u)

def traced (r : ℕ → ℤ) (i : ℕ) (H : Record A → ℝ → ℝ) (w : Record A) (u : ℝ) :=
  d.trail r i w u * H w (d.coord i w.1 u)

theorem traced_zero (r : ℕ → ℤ) (H : Record A → ℝ → ℝ) :
    d.traced r 0 H = H := by
  funext w u
  simp only [traced,trail,range_zero,prod_empty,one_mul,coord]

theorem traced_step (r : ℕ → ℤ) (i : ℕ) (H : Record A → ℝ → ℝ) :
    d.traced r (i+1) H =
      d.traced r i (fun w u => d.selected r i w u * pullLog (d.n i+1) H w u) := by
  funext w u
  simp only [traced,trail,prod_range_succ,coord,pullLog,mul_assoc]

theorem traced_test (r : ℕ → ℤ) (i : ℕ) {H : Record A → ℝ → ℝ} (hh : BTest H) :
    BTest (d.traced r i H) := by
  induction i generalizing H with
  | zero => rwa [d.traced_zero]
  | succ i ih =>
    rw [d.traced_step]
    exact ih ((d.selected_bound r i).mul (hh.pull _))

variable {d} (R : Reports d ι)

/-- Eliminate all completed reset coordinates in reverse order. The left side
    uses the convolution filter. The right side evaluates the original
    log increments on the same record, beginning with the initial density. -/
theorem Reports.history_law (hm : ∀ x y, (∫ u, d.initial.f x y u) ≤ 1)
    (r : ℕ → ℤ) (i : ℕ) {H : Record A → ℝ → ℝ} (hh : BTest H) (ho : R.Observed i H) :
    (∫ w, pairValue (d.entering r i) H w ∂recordLaw p q) =
      ∫ w, pairValue (d.entering r 0) (d.traced r i H) w ∂recordLaw p q := by
  induction i generalizing H with
  | zero => rw [d.traced_zero]
  | succ i ih =>
    rw [R.pair_step hm r i hh ho,d.traced_step]
    exact ih ((d.selected_bound r i).mul (hh.pull _))
      (R.mul_observed (R.selected_observed r i) (R.pull_observed ho))

end FilterChain
end Irregular
