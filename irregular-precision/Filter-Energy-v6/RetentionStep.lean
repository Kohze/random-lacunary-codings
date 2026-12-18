import RawIntegral
import MatchedMass
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

variable {S : ℕ → Finset ℤ}

def retained (i t : ℕ) (w : Scales × Letters A) := ∫ z, d.rawTotal i t w.1 w.2 z

def successor (i t : ℕ) := if t < d.n i then i else i+1

theorem retention_step (hc : d.Covers S) (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (w : Scales × Letters A) :
    0 ≤ d.retained i t w ∧
    d.retained (d.successor i t) (t+1) w ≤ d.retained i t w + d.massDelta i t w := by
  refine ⟨integral_nonneg (d.raw_nonneg i ht w.1 w.2),?_⟩
  unfold retained massDelta
  rw [add_sub_cancel]
  by_cases h : t < d.n i
  · have h' := mem_Icc.mpr (And.intro ((mem_Icc.mp ht).1.trans (Nat.le_succ _)) (Nat.succ_le_of_lt h))
    simp only [successor,nextMass,h,ite_true]
    exact integral_mono (d.raw_int hc i h' w.1 w.2)
      (d.letter_int i h' w.1 w.2 (d.raw_int hc i ht w.1 w.2))
      (d.raw_step hc i (mem_Ico.mpr ⟨(mem_Icc.mp ht).1,h⟩) w.1 w.2)
  have e : t = d.n i := le_antisymm (mem_Icc.mp ht).2 (le_of_not_gt h)
  subst t
  simp only [successor,nextMass,lt_self_iff_false,ite_false,← d.total_transition hc,← d.start i]
  have h' := mem_Icc.mpr (And.intro le_rfl (d.block (i+1)).hsn)
  exact integral_mono (d.raw_int hc (i+1) h' w.1 w.2)
    (d.letter_int (i+1) h' w.1 w.2 (d.incoming_int S (i+1) w.1 w.2))
    (d.raw_first hc (i+1) w.1 w.2)

end FilterChain
end Irregular
