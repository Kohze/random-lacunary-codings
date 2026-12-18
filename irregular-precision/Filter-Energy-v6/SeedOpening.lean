import ExperimentBound
import OpeningBound
import SeedReset
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)
open ProbabilityTheory
variable {d} {C : ℝ} {τ : Type*}

theorem Seed.opening_int (a : d.Seed) : Integrable d.opening (recordLaw p q) := by
  let L := fun w : Record A => fun u => (d.block 0).L w.1 u (d.s 0) (w.2 (d.s 0))
  have ht := mem_Icc.mpr (And.intro le_rfl (d.block 0).hsn)
  have hl : BTest L := by
    refine ⟨((d.block 0).hl (d.s 0)).comp
      (show Measurable (fun z : Record A × ℝ => ((z.1.1,z.2),z.1.2 (d.s 0))) by fun_prop),
      |(d.block 0).D₀|,abs_nonneg _,?_⟩
    intro w u
    have h := (d.block 0).hn w.1 u (d.s 0) ht (w.2 (d.s 0))
    rw [abs_of_nonneg (show 0 ≤ L w u from h.1)]
    exact h.2.trans (le_abs_self _)
  exact (pair_value_int (p:=p) (q:=q) (d.entering_mass a.start_mass (fun _ => 0) 0) hl).sub
    (integrable_const (1:ℝ))

def seedOfReset (r : Report (p (d.s 0)) ι)
    {f : Scales → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) (hn : ∀ x u, 0 ≤ f x u)
    (hi : ∀ x, Integrable (f x)) (hm : ∀ x, (∫ u, f x u) ≤ 1)
    (he : ∀ᵐ x ∂Measure.infinitePi p, (∫ u, f x u) = 1)
    (h : ∀ x y, d.initial.f x y = seedReset r f x) : d.Seed where
  g := seedReset r f
  joint := (seed_reset r hf hn hi hm he).1
  nonneg := (seed_reset r hf hn hi hm he).2.1
  mass := (seed_reset r hf hn hi hm he).2.2.2.1
  unit := (seed_reset r hf hn hi hm he).2.2.2.2
  initial := h

end FilterChain
end Irregular
