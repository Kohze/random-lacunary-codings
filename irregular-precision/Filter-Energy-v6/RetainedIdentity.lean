import TraceSum
import TraceEvent
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

variable {d} (R : Reports d ι)

theorem Reports.retained_identity {S : ℕ → Finset ℤ} (hc : d.Covers S)
    (hm : ∀ x y, (∫ u, d.initial.f x y u) ≤ 1) (i : ℕ)
    {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i)) {E : Set (Record A)}
    (he : MeasurableSet E) (hv : R.Visible i E) :
    (∫ w in E, d.retained i t w ∂recordLaw p q) =
      ∫ w in E, (∫ u, d.initial.f w.1 w.2 u * d.liveWeight i t w u) ∂recordLaw p q := by
  let I := classWords i S
  let f := fun a : Fin i → ℤ => d.entering (extendWord a) i
  let g := fun a : Fin i → ℤ => d.gate (extendWord a) i t
  let T := fun a : Fin i → ℤ => d.traced (extendWord a) i (g a)
  let F := fun w : Record A => d.initial.f w.1 w.2
  have hf : FiniteMass F := d.entering_mass hm (fun _ => 0) 0
  have hh (a) : BTest (T a) := d.traced_test _ i (d.gate_bound _ i ht)
  have hsum : d.retained i t = fun w => ∑ a ∈ I, pairValue (f a) (g a) w :=
    funext (d.retained_sum hc hm i ht)
  have hleft (a) : Integrable (pairValue (f a) (g a)) (recordLaw p q) :=
    pair_value_int (d.entering_mass hm _ _) (d.gate_bound _ i ht)
  have hright (a) : Integrable (pairValue F (T a)) (recordLaw p q) := pair_value_int hf (hh a)
  have heq (a) : (∫ w in E, pairValue (f a) (g a) w ∂recordLaw p q) =
      ∫ w in E, pairValue F (T a) w ∂recordLaw p q :=
    R.history_event hm _ i ht he hv
  rw [hsum,integral_finsetSum _ (fun a _ => (hleft a).integrableOn)]
  simp_rw [heq]
  rw [← integral_finsetSum _ (fun a _ => (hright a).integrableOn)]
  apply integral_congr_ae
  filter_upwards with w
  unfold pairValue
  rw [← integral_finsetSum _ (fun a _ => pair_product_int hf (hh a) w)]
  apply integral_congr_ae
  filter_upwards with u
  rw [← mul_sum]
  exact congrArg (F w u * ·) (d.traced_sum hc i ht w u)

end FilterChain
end Irregular
