import HistoryLaw
import TrueGate
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

open scoped Classical

def realized (w : Record A) (u : ℝ) (i : ℕ) : ℤ :=
  ⌈(Icc (d.s i) (d.n i)).sup' (nonempty_Icc.mpr (d.block i).hsn) (fun j =>
    (∑ k ∈ Icc (d.s i) j, log ((d.block i).L w.1 (d.coord i w.1 u) k (w.2 k))) -
      max ((d.block i).V w.1 j - (d.block i).G) 0)⌉

def live (i t : ℕ) (w : Record A) (u : ℝ) : Prop :=
  (∀ k < i, d.logSafe (d.realized w u) k (d.n k) w (d.coord k w.1 u)) ∧
    d.logSafe (d.realized w u) i t w (d.coord i w.1 u)

def jointLive (i t : ℕ) : Set ((Scales × ℝ) × Letters A) :=
  {z | d.live i t (z.1.1,z.2) z.1.2}

def trueWeight (i t : ℕ) (w : Record A) (u : ℝ) :=
  (∏ k ∈ range i, d.blockWeight k (d.n k) w (d.coord k w.1 u)) *
    d.blockWeight i t w (d.coord i w.1 u)

def liveWeight (i t : ℕ) (w : Record A) (u : ℝ) :=
  if d.live i t w u then d.trueWeight i t w u else 0

end FilterChain
end Irregular
