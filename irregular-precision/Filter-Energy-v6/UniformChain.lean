import MatchedBound
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

open Filter
open scoped Topology
namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

variable [Countable A] [MeasurableSingletonClass A]

structure Budget (d : FilterChain p q κ) (ι : Type*) (C : ℝ) where
  i : ℕ → ℕ
  S : ℕ → Finset ℤ
  K : ℝ
  hK : 0 ≤ K
  hC : 3*K^2 ≤ C
  hc : d.Covers S
  ht : ∀ t ≥ d.s 0, t ∈ Icc (d.s (i t)) (d.n (i t))
  hi : ∀ t ≥ d.s 0, (i t:ℝ) ≤ K * log (2+(t:ℝ))
  hs : ∀ t ≥ d.s 0, ∀ j < i t, ((S j).card:ℝ) ≤ exp (K*log (2+(t:ℝ)))
  hp : ∀ t ≥ d.s 0, ∀ j < i t, d.price j ≤ exp (K*log (2+(t:ℝ)))
  test : ∀ t ≥ d.s 0, ∃ T : Test p q ι t, d.Matches (i t) t T ∧
    T.D * exp (d.R (i t)) * d.initial.energy p q ≤ C^2 * exp (C*(log (2+(t:ℝ)))^2)

variable {C : ℝ}

theorem budget_cost (b : Budget d ι C) (t : ℕ) (ht : d.s 0 ≤ t) :
    Integrable (d.massDelta (b.i t) t) (recordLaw p q) ∧
    (∫ w, |d.massDelta (b.i t) t w| ∂recordLaw p q) ≤ innovationCost C t := by
  obtain ⟨T,hm,hE⟩ := b.test t ht
  have h := d.delta_bound b.hc _ (b.ht t ht) T hm b.hK (b.hi t ht) (b.hs t ht)
    (b.hp t ht) hE b.hC
  exact ⟨h.1,h.2.1⟩

def futureCost (b : Budget d ι C) (j : ℕ) :=
  ∫ w, |d.massDelta (b.i (d.s 0+j)) (d.s 0+j) w| ∂recordLaw p q

theorem budget_series (b : Budget d ι C) :
    Summable (d.futureCost b) ∧
    ∑' j, d.futureCost b j ≤ ∑' j, innovationCost C (d.s 0+j) := by
  have hC : 0 ≤ C := le_trans (by positivity) b.hC
  have hs : Summable fun j => innovationCost C (d.s 0+j) := by
    simpa only [add_comm] using (summable_nat_add_iff (d.s 0)).mpr (innovation_summable hC)
  have hle (j) : d.futureCost b j ≤ innovationCost C (d.s 0+j) :=
    (d.budget_cost b _ (Nat.le_add_right _ _)).2
  have hu := Summable.of_nonneg_of_le (fun j => show 0 ≤ d.futureCost b j from
    integral_nonneg fun _ => abs_nonneg _) hle hs
  exact ⟨hu,hu.tsum_le_tsum hle hs⟩

theorem restart_limit (D : ℕ → FilterChain p q κ) (B : ∀ m, Budget (D m) ι C)
    (hs : Tendsto (fun m => (D m).s 0) atTop atTop) {startup : ℕ → ℝ}
    (hz : Tendsto startup atTop (𝓝 0)) :
    Tendsto (fun m => startup m + ∑' j, (D m).futureCost (B m) j) atTop (𝓝 0) := by
  have hc : 0 ≤ C := le_trans (by positivity) (B 0).hC
  have hu : Tendsto (fun m => ∑' j, (D m).futureCost (B m) j) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((innovation_tail hc).comp hs)
      (fun _ => tsum_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun m => ((D m).budget_series (B m)).2)
  simpa only [add_zero] using hz.add hu

end FilterChain
end Irregular
