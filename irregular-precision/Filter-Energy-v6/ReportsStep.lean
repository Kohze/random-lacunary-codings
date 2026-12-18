import ReportSystem
import ChainGate
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

theorem outgoing_past (r : ℕ → ℤ) (i : ℕ) (w : Record A) (a : ℝ) :
    d.outgoing r i (reroll (d.n i+1) w a) = d.outgoing r i w := by
  let x := Function.update w.1 (d.n i+1) a
  have hx : ∀ j, j ≤ d.n i → x j = w.1 j :=
    fun j hj => Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hj)) _ _
  have hl (j) (hj : j ∈ Icc (d.s i) (d.n i)) (u : ℝ) :
      (d.block i).L x u j (w.2 j) = (d.block i).L w.1 u j (w.2 j) := by
    have h := (d.block i).hlaw j hj x w.1 (fun k hk => hx k (hk.trans (mem_Icc.mp hj).2))
    exact congrFun (congrFun h u) (w.2 j)
  have hv (j) (hj : j ∈ Icc (d.s i) (d.n i)) : (d.block i).V x j = (d.block i).V w.1 j :=
    (d.block i).hscale j hj _ _ (fun k hk => hx k (hk.trans (mem_Icc.mp hj).2))
  have hf := (d.profile r i).past w.2 x w.1 (fun j hj => hx j (hj.trans (d.block i).hsn))
  rw [d.outgoing_eq,d.outgoing_eq]
  simp only [reroll]
  rw [show (d.profile r i).f (Function.update w.1 (d.n i+1) a) w.2 = _ from hf]
  funext u
  exact (terminal_congr (d.block i).hsn (r i) (d.block i).G
    (L:=(d.block i).L x) (L':=(d.block i).L w.1) (x:=w.2) (x':=w.2)
    hl hv ((d.profile r i).f w.1 w.2) (historyCharge r i) u).2

variable {d} (R : Reports d ι)

theorem Reports.selected_observed (r : ℕ → ℤ) (i : ℕ) :
    R.Observed i (d.selected r i) := by
  intro j hj w x y h
  obtain ⟨hv,hl⟩ := R.visible i j hj w.1 x y h
  funext u
  simp only [selected,reroll,hv,hl]

theorem Reports.gate_observed (r : ℕ → ℤ) (i t : ℕ) :
    R.Observed i (d.gate r i t) := by
  intro j hj w x y h
  obtain ⟨hv,hl⟩ := R.visible i j hj w.1 x y h
  funext u
  simp only [gate,reroll,hv,hl]

theorem Reports.pair_step (hm : ∀ x y, (∫ u, d.initial.f x y u) ≤ 1)
    (r : ℕ → ℤ) (i : ℕ) {H : Record A → ℝ → ℝ} (hh : BTest H) (ho : R.Observed (i+1) H) :
    (∫ w, pairValue (d.entering r (i+1)) H w ∂recordLaw p q) =
      ∫ w, pairValue (d.entering r i)
        (fun v u => d.selected r i v u * pullLog (d.n i+1) H v u) w ∂recordLaw p q := by
  have he (w : Record A) :
      d.entering r (i+1) w = spread ((R.rep i).kernel (w.1 (d.n i+1))) (d.outgoing r i w) := by
    rw [← R.kernel,d.outgoing_eq]
    rfl
  rw [pair_reset (R.rep i) (d.outgoing_mass hm r i) (d.entering_mass hm r (i+1)) hh
    (d.outgoing_past r i) he (ho i (Nat.lt_succ_self _))]
  simp only [pairValue,outgoing,mul_assoc]

end FilterChain
end Irregular
