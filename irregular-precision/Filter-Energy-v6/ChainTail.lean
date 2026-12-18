import ChainInnovation
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

structure Test (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] (ι : Type*) (t : ℕ) where
  b : Option (Reading (p (t+1)) ι)
  W : A → ℝ → ℝ
  a : ℝ
  c : ℝ
  D : ℝ
  ρ : ℝ → ℝ
  hd : 0 ≤ D
  ha : 0 < a
  hr : Measurable ρ
  hn : ∀ x, 0 ≤ ρ x
  hm : p (t+1) = (volume.restrict (Set.Ioc a c)).withDensity (fun x => ENNReal.ofReal (ρ x))
  hw : Measurable (Function.uncurry W)
  ho : ∀ᵐ y ∂q (t+1), OscillationBound a c ρ (fun v => ((W y v-1:ℝ):ℂ)) D

variable [Countable A] [MeasurableSingletonClass A]

theorem innovation_bound {S : ℕ → Finset ℤ} (hc : d.Covers S)
    (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i)) (T : Test p q ι t)
    {K C : ℝ} (hK : 0 ≤ K) (hi : (i:ℝ) ≤ K * log (2+(t:ℝ)))
    (hs : ∀ j < i, ((S j).card:ℝ) ≤ exp (K*log (2+(t:ℝ))))
    (hp : ∀ j < i, d.price j ≤ exp (K*log (2+(t:ℝ))))
    (hE : T.D * exp (d.R i) * d.initial.energy p q ≤ C^2 * exp (C*(log (2+(t:ℝ)))^2))
    (hC : 3*K^2 ≤ C) :
    Integrable (d.innovation i t T.b T.W) (recordLaw p q) ∧
    (∫ w, |d.innovation i t T.b T.W w| ∂recordLaw p q) ≤ innovationCost C t := by
  obtain ⟨hi',he⟩ := d.total_decay hc i ht hK hi hs hp
  obtain ⟨hu,hv⟩ := d.innovation_square hc i ht T.b T.ha T.hr T.hn T.hm T.hw T.ho hi'
  exact innovation_of_square _ _ _ (d.innovation_measurable hc i t T.b T.hw) hu
    (hv.trans (mul_le_mul_of_nonneg_left he (mul_nonneg T.hd (exp_pos _).le)))
    hE (le_trans (by positivity) hC) hC

theorem innovation_series {S : ℕ → Finset ℤ} (hc : d.Covers S)
    (i : ℕ → ℕ) (T : ∀ t, Test p q ι t) {K C : ℝ} (hK : 0 ≤ K) (hC : 3*K^2 ≤ C)
    (hg : ∀ t ≥ d.s 0, t ∈ Icc (d.s (i t)) (d.n (i t)) ∧
      (i t:ℝ) ≤ K * log (2+(t:ℝ)) ∧
      (∀ j < i t, ((S j).card:ℝ) ≤ exp (K*log (2+(t:ℝ)))) ∧
      (∀ j < i t, d.price j ≤ exp (K*log (2+(t:ℝ)))) ∧
      (T t).D * exp (d.R (i t)) * d.initial.energy p q ≤ C^2 * exp (C*(log (2+(t:ℝ)))^2)) :
    Summable fun t => ∫ w, |d.innovation (i t) t (T t).b (T t).W w| ∂recordLaw p q := by
  apply (innovation_summable (le_trans (by positivity) hC)).of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_ge_atTop (d.s 0)] with t h
  obtain ⟨ht,hi,hs,hp,hE⟩ := hg t h
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact (d.innovation_bound hc _ ht (T t) hK hi hs hp hE hC).2

end FilterChain
end Irregular
