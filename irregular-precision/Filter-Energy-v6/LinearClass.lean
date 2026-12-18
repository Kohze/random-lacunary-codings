import ClassCancel
import LinearBlock
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    {s n : ℕ} {hsn : s ≤ n} {r : ℤ}

/-- The incoming data, scale field, kernels and coordinates are supplied
    separately from the product reference letters. The selection E may
    inspect the terminal word. No conditioning on this selection is used. -/
theorem linear_class (μ : Measure Ω) [SFinite μ] (P : Ω → ClassPath A hsn r)
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] {C J : ℝ}
    (hm : ∀ ω, ∀ j ∈ Ico s n, ∀ u, (∫ y, (P ω).L u (j+1) y ∂q (j+1)) ≤ 1) :
    let ν := μ.prod (Measure.infinitePi q)
    let W := fun z : Ω × (ℕ → A) => (P z.1).readWord z.2
    let U := fun j z => (W z).level j
    let Z := fun j z => (W z).delta j
    let Y := fun z => (W z).output
    (∀ j, Measurable (U j)) → (∀ j, Measurable (Z j)) → Measurable Y →
    Integrable (fun z => U s z ^ 2) ν → (∫ z, U s z ^ 2 ∂ν) ≤ C →
    (∀ j ∈ Ico s n, Integrable (fun z => Z j z ^ 2) ν) →
    (∀ j ∈ Ico s n, (∫ z, Z j z ^ 2 ∂ν) ≤ J) →
    Integrable (fun z => Y z ^ 2) ν ∧
    (∫ z, Y z ^ 2 ∂ν) ≤ C + ((n-s:ℕ):ℝ)*J := by
  intro ν W U Z Y hu hz hy ha ha' hi hi'
  refine linear_block ν hsn hu hz hy ha ha' hi hi'
    (fun j hj => ae_of_all _ fun z => (W z).level_update hj)
    (ae_of_all _ fun z => (W z).output_level) ?_
  intro j hj hc
  rw [integral_prod _ hc]
  apply integral_nonpos_of_ae
  filter_upwards [hc.prod_right_ae] with ω hω
  exact class_cancel (P ω) q hj (hm ω j hj) hω

end Irregular
