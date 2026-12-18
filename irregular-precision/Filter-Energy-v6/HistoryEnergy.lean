import FreshCost

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

theorem channel_fresh_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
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
    (L : ℝ) :
    let h := fun x => ((W (label (Int.fract x))/p - 1 : ℝ) : ℂ)
    let C := modeCost (∑ i ∈ S, ‖channelCenter W p i‖ / π) M
    let H := ∑ i ∈ S, ‖channelCenter W p i‖
    FreshBound a b ρ ψ T B h L G (max (C*c*(b*N)*exp L) (H^2)) := by
  intro h C H
  exact ⟨hr,hp,label_likelihood_measurable hpart W p,hB,fun x => (hrb x).1,fun x => (hpb x).1,
    (sq_nonneg _).trans (le_max_right _ _), fun _ hf hi hs s =>
      channel_kernel ha hab hr hr' hrb hr₁ hp hp' hpb hp₁ hps hpart hlr W hpos havg T B hB
        hd hcard hf hi hs s⟩

variable {Ω κ : Type*} [MeasurableSpace Ω]
    {a b L G U : ℝ} {ρ ψ : ℝ → ℝ} {T : Finset κ} {B : κ → Set ℝ} {h : ℝ → ℂ}

/-- Integrating the clipped inequality over a random incoming profile. -/
theorem history_energy (hc : FreshBound a b ρ ψ T B h L G U)
    (μ : Measure Ω) {F : Ω → ℝ → ℂ} {s : Ω → ℝ}
    (hf : Measurable (Function.uncurry F)) (hs : Measurable s)
    (hi : ∀ᵐ ω ∂μ, Integrable (fun u => ‖F ω u‖^2))
    (hz : ∀ᵐ ω ∂μ, ∀ u, u ∉ Set.Icc (-L) L → F ω u = 0)
    (he : Integrable (fun ω => exp (-max (s ω-G) 0) * ∫ u, ‖F ω u‖^2) μ) :
    Integrable (fun ω => freshCost a b ρ ψ T B h (F ω) (s ω)) μ ∧
    (∫ ω, freshCost a b ρ ψ T B h (F ω) (s ω) ∂μ) ≤
      U * ∫ ω, exp (-max (s ω-G) 0) * (∫ u, ‖F ω u‖^2) ∂μ := by
  obtain ⟨hr,hp,hh,hB,hr₀,hp₀,_,hbound⟩ := hc
  have hle : (fun ω => freshCost a b ρ ψ T B h (F ω) (s ω)) ≤ᵐ[μ]
      (fun ω => U * (exp (-max (s ω-G) 0) * ∫ u, ‖F ω u‖^2)) := by
    filter_upwards [hi,hz] with ω hω hω'
    rw [← mul_assoc]
    exact hbound _ (hf.comp measurable_prodMk_left) hω hω' _
  have hj : Integrable (fun ω => freshCost a b ρ ψ T B h (F ω) (s ω)) μ := by
    refine (he.const_mul U).mono' (fresh_measurable a b T B hr hp hh hB hf hs).aestronglyMeasurable ?_
    filter_upwards [hle] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (fresh_nonneg _ _ _ _ _ _ _ hr₀ hp₀)]
    exact hw
  refine ⟨hj,?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hj (he.const_mul U) hle

end Irregular
