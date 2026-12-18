import HistoryLaw
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

theorem pair_gate (r : ℕ → ℤ) (i t : ℕ) (w : Record A) (u : ℝ) :
    d.entering r i w u * d.gate r i t w u =
      cutDensity ((d.profile r i).f w.1 w.2) ((d.block i).L w.1) (d.s i) t
        (budgetCap ((d.block i).V w.1) (historyCharge r i)) (u,w.2) := by
  simp only [gate,entering,cutDensity,Set.indicator]
  split <;> simp

theorem retained_sum {S : ℕ → Finset ℤ} (hc : d.Covers S)
    (hm : ∀ x y, (∫ u, d.initial.f x y u) ≤ 1) (i : ℕ)
    {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i)) (w : Record A) :
    d.retained i t w = ∑ a ∈ classWords i S, pairValue (d.entering (extendWord a) i)
      (d.gate (extendWord a) i t) w := by
  unfold retained pairValue
  rw [← integral_finsetSum _ (fun a _ =>
    pair_product_int (d.entering_mass hm (extendWord a) i) (d.gate_bound (extendWord a) i ht) w)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [d.raw_sum hc,d.pair_gate,rawTerm]

variable {d} (R : Reports d ι)

def Reports.Visible (i : ℕ) (E : Set (Record A)) : Prop :=
  ∀ j < i, ∀ w x y, (R.rep j).readout.g x = (R.rep j).readout.g y →
    (reroll (d.n j+1) w x ∈ E ↔ reroll (d.n j+1) w y ∈ E)

theorem Reports.history_event (hm : ∀ x y, (∫ u, d.initial.f x y u) ≤ 1)
    (r : ℕ → ℤ) (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    {E : Set (Record A)} (he : MeasurableSet E) (hv : R.Visible i E) :
    (∫ w in E, pairValue (d.entering r i) (d.gate r i t) w ∂recordLaw p q) =
      ∫ w in E, pairValue (d.entering r 0) (d.traced r i (d.gate r i t)) w ∂recordLaw p q := by
  let H := fun w u => E.indicator (fun z => d.gate r i t z u) w
  have hh : BTest H := by
    obtain ⟨h,B,hB,hb⟩ := d.gate_bound r i ht
    refine ⟨h.indicator (he.preimage measurable_fst),B,hB,?_⟩
    intro w u
    by_cases hw : w ∈ E
    · simpa only [H,Set.indicator_of_mem hw] using hb w u
    simpa [H,hw]
  have ho : R.Observed i H := by
    intro j hj w a b h
    funext u
    by_cases ha : reroll (d.n j+1) w a ∈ E
    · simp only [H,Set.indicator_of_mem ha,Set.indicator_of_mem ((hv j hj w a b h).mp ha),
        R.gate_observed r i t j hj w a b h]
    simp only [H,Set.indicator_of_notMem ha,Set.indicator_of_notMem (mt (hv j hj w a b h).mpr ha)]
  rw [← integral_indicator he,← integral_indicator he]
  refine Eq.trans ?_ ((R.history_law hm r i hh ho).trans ?_)
  · apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ E <;> simp [pairValue,H,hw]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ E <;> simp [pairValue,traced,H,hw]

end FilterChain
end Irregular
