import SplitWords
import RawSteps
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

variable {S : ℕ → Finset ℤ}

theorem raw_spread_int (i : ℕ) (w : Fin i → ℤ) (x : Scales) (y : Letters A) (z : ℝ) :
    Integrable (fun u => (d.block i).K x (z-u) * d.rawTerm i (d.n i) w x y u) := by
  let H := (d.block i).path (d.profile (extendWord w) i) (historyCharge (extendWord w) i)
    0 x y y z
  exact cut_spread_int (d.block i).hsn H.hf H.hfm H.hl
    (fun u j hj a => (H.hn u j hj a).1) H.hk H.hkm (budgetCap H.V H.B) y z
    (spread_int z H.hkm H.hk₂ H.hfm H.hf₂)

theorem extend_profile (i : ℕ) (w : Fin i → ℤ) (r : ℤ) (x : Scales) (y : Letters A) (z : ℝ) :
    (d.profile (extendWord (Fin.snoc w r)) (i+1)).f x y z =
      ∫ u, (d.block i).K x (z-u) *
        (finalClass ((d.block i).L x) (d.block i).hsn ((d.block i).V x) (d.block i).G r).indicator
          (fun v => d.rawTerm i (d.n i) w x v.2 v.1) (u,y) := by
  obtain ⟨he,hr⟩ := extend_snoc w r
  have hb : historyCharge (extendWord (Fin.snoc w r)) i = historyCharge (extendWord w) i :=
    sum_congr rfl (fun j hj => by rw [he j (mem_range.mp hj)])
  rw [profile,d.profile_eq i he,hb,hr]
  apply integral_congr_ae
  filter_upwards with u
  change (d.block i).K x (z-u) * classOutput ((d.profile (extendWord w) i).f x y) ((d.block i).L x) (d.s i) (d.n i) ((d.block i).V x) (historyCharge (extendWord w) i) (finalClass ((d.block i).L x) (d.block i).hsn ((d.block i).V x) (d.block i).G r) y u = _
  unfold classOutput
  simp only [Set.indicator,rawTerm]
  
theorem total_transition (hc : d.Covers S) (i : ℕ) (x : Scales) (y : Letters A) (z : ℝ) :
    d.incomingTotal S (i+1) x y z =
      spread ((d.block i).K x) (d.rawTotal i (d.n i) x y) z := by
  let E := fun r => finalClass ((d.block i).L x) (d.block i).hsn
    ((d.block i).V x) (d.block i).G r
  let J := fun (w : Fin i → ℤ) (u : ℝ) => (d.block i).K x (z-u) * d.rawTerm i (d.n i) w x y u
  let U := fun r => {u | (u,y) ∈ E r}
  have hu (r) : MeasurableSet (U r) :=
    (((d.block i).path (d.profile (fun _ => 0) i) 0 r x y y z).hme).preimage
      measurable_prodMk_right
  have hh (w : Fin i → ℤ) (r : ℤ) :
      (d.profile (extendWord (Fin.snoc w r)) (i+1)).f x y z =
        ∫ u, (U r).indicator (J w) u := by
    rw [d.extend_profile]
    apply integral_congr_ae
    filter_upwards with u
    by_cases h : (u,y) ∈ E r
    · exact (congrArg ((d.block i).K x (z-u) * ·) (Set.indicator_of_mem h _)).trans
        (Set.indicator_of_mem (show u ∈ U r from h) (J w)).symm
    rw [Set.indicator_of_notMem (show u ∉ U r from h)]
    change _ * (E r).indicator _ (u,y) = _
    rw [Set.indicator_of_notMem h,mul_zero]
  rw [incomingTotal,split_words,spread]
  simp_rw [hh,d.raw_sum hc,mul_sum]
  rw [integral_finsetSum _ (fun w _ => d.raw_spread_int i w x y z)]
  apply sum_congr rfl
  intro w _
  rw [← integral_finsetSum _ (fun r _ => (d.raw_spread_int i w x y z).indicator (hu r))]
  apply integral_congr_ae
  filter_upwards with u
  obtain ⟨r,hr⟩ : ∃ r, (u,y) ∈ E r := ⟨_,rfl⟩
  rw [sum_eq_single_of_mem r (hc i x u y r hr)]
  · exact Set.indicator_of_mem (show u ∈ U r from hr) _
  intro k _ hk
  exact Set.indicator_of_notMem (show u ∉ U k from fun h =>
    hk (Eq.trans (Eq.symm (show _ = k from h)) hr)) _

end FilterChain
end Irregular
