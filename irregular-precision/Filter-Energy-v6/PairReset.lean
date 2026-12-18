import PairValue
import FiberSum
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

structure Report (m : Measure ℝ) [IsProbabilityMeasure m] (ι : Type*) where
  readout : Reading m ι
  a : ℝ
  b : ℝ
  ψ : ℝ → ℝ
  ha : 0 < a
  hp : Measurable ψ
  hi : Integrable ψ
  hn : ∀ x, 0 ≤ ψ x
  hs : ∀ x, x ∉ Set.Icc a b → ψ x = 0
  hm : m = volume.withDensity (fun x => ENNReal.ofReal (ψ x))

variable {ι : Type*} {j : ℕ}

def Report.kernel {m : Measure ℝ} [IsProbabilityMeasure m] (r : Report m ι) (x : ℝ) :=
  logBin r.ψ (fun i => {v | r.readout.g v = i}) (r.readout.g x)

def respects (j : ℕ) (g : ℝ → ι) (H : Record A → ℝ → ℝ) : Prop :=
  ∀ w x y, g x = g y → H (reroll j w x) = H (reroll j w y)

def pullLog (j : ℕ) (H : Record A → ℝ → ℝ) (w : Record A) (u : ℝ) :=
  H w (u + log (w.1 j))

theorem BTest.pull {H : Record A → ℝ → ℝ} (hh : BTest H) (j : ℕ) :
    BTest (pullLog j H) := by
  obtain ⟨B,hB,hb⟩ := hh.2
  have h : Measurable fun z : Record A × ℝ => (z.1,z.2 + log (z.1.1 j)) := by fun_prop
  exact ⟨hh.1.comp h,B,hB,fun w u => hb _ _⟩

theorem pair_reset (r : Report (p j) ι) {F G H : Record A → ℝ → ℝ}
    (hf : FiniteMass F) (hg : FiniteMass G) (hh : BTest H)
    (hp : ∀ w x, F (reroll j w x) = F w)
    (hk : ∀ w, G w = spread (r.kernel (w.1 j)) (F w))
    (ho : respects j r.readout.g H) :
    (∫ w, pairValue G H w ∂recordLaw p q) =
      ∫ w, pairValue F (pullLog j H) w ∂recordLaw p q := by
  rw [reroll_int j (pair_value_int hg hh),reroll_int j (pair_value_int hf (hh.pull j))]
  apply integral_congr_ae
  filter_upwards with w
  obtain ⟨B,_,hb⟩ := hh.2
  have h := fiber_sum r.readout r.ha r.hp r.hi r.hn r.hs r.hm (f:=F w)
    (H:=fun x => H (reroll j w x)) (hf.1.comp measurable_prodMk_left)
    (hf.section_int w) (fun _ => hh.1.comp measurable_prodMk_left) (fun x u => hb _ u) (ho w)
  have hv (x : ℝ) : (reroll j w x).1 j = x := Function.update_self _ _ _
  simp only [pairValue,hk,hp,pullLog,hv]
  exact h.symm

end Irregular
