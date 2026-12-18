import LogBins
import ClippedKernel
import LabelPartition
open MeasureTheory Real Filter Finset
noncomputable section
namespace Irregular

/-- On a fixed incoming coordinate profile, the exact centered likelihood
    and the true reset-bin probabilities obey the clipped energy inequality.
    The two multiplier densities may be different. -/
theorem channel_kernel {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ ψ : ℝ → ℝ} {M N : ℝ}
    (hr : Measurable ρ) (hr' : Integrable ρ)
    (hrb : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ M) (hr₁ : (∫ x, ρ x) = 1)
    (hp : Measurable ψ) (hp' : Integrable ψ)
    (hpb : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ N) (hp₁ : (∫ x, ψ x) = 1)
    (hps : ∀ x, x ∉ Set.Icc a b → ψ x = 0)
    {ι : Type*} {S : Finset ι} {l r : ι → ℝ} {label : ℝ → ι}
    (hpart : LabelPartition S l r label)
    (hlr : ∀ i ∈ S, 0 ≤ l i ∧ l i ≤ r i ∧ r i ≤ 1)
    (W : ι → ℝ) {p : ℝ} (hpos : 0 < p) (havg : ∑ i ∈ S, (r i-l i)*W i = p)
    {κ : Type*} (T : Finset κ) (B : κ → Set ℝ)
    (hB : ∀ i ∈ T, MeasurableSet (B i)) (hd : Set.PairwiseDisjoint (↑T) B)
    {c G : ℝ} (hcard : (T.card:ℝ) ≤ c * exp G)
    {F : ℝ → ℂ} (hf : Measurable F) (hi : Integrable (fun u => ‖F u‖^2))
    {L : ℝ} (hs : ∀ u, u ∉ Set.Icc (-L) L → F u = 0) (s : ℝ) :
    let h := fun x => ((W (label (Int.fract x))/p - 1 : ℝ) : ℂ)
    let C := modeCost (∑ i ∈ S, ‖channelCenter W p i‖ / π) M
    let H := ∑ i ∈ S, ‖channelCenter W p i‖
    ∑ i ∈ T, (∫ y in B i, ψ y) * binResponse F (logDensity ψ) ρ h s a b (exp ⁻¹' B i) ≤
      max (C*c*(b*N)*exp L) (H^2) * exp (-max (s-G) 0) * ∫ u, ‖F u‖^2 := by
  intro h C H
  obtain ⟨hm,hg,hgb,hg₁⟩ := log_density ha hab hp hp' hpb hps hp₁
  have hM := (hrb 0).1.trans (hrb 0).2
  have ho := label_oscillation ha hab hM hr (ae_of_all _ hrb) hpart hlr W hpos havg
  have hH (y : ℝ) : ‖h y‖ ≤ H := by
    have he := (hpart (Int.fract y) ⟨Int.fract_nonneg y,Int.fract_lt_one y⟩).1
    exact single_le_sum (f:=fun i => ‖channelCenter W p i‖) (fun _ _ => norm_nonneg _) he
  have hr₀ : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x := ae_of_all _ fun x => (hrb x).1
  have hmass : (∫ x in Set.Ioc a b, ρ x) ≤ 1 :=
    (setIntegral_le_integral hr' (ae_of_all _ fun x => (hrb x).1)).trans_eq hr₁
  have hdis : Set.PairwiseDisjoint (↑T) (fun i => exp ⁻¹' B i) :=
    fun _ hi _ hj hne => log_bins_disjoint (hd hi hj hne)
  apply le_trans _ (clipped_kernel s ha hf hr (label_likelihood_measurable hpart W p) hr₀ hi hs ho
    ((hgb 0).1.trans (hgb 0).2) hm hg (ae_of_all _ hgb)
    hr'.integrableOn hmass (fun u => (hgb u).1) hg₁.le hH T (fun i => exp ⁻¹' B i)
    (fun i hi => (hB i hi).preimage Real.measurable_exp) hdis hcard)
  exact le_of_eq (sum_congr rfl fun i hi => by rw [log_bin_mass ha hps (hB i hi)])

end Irregular
