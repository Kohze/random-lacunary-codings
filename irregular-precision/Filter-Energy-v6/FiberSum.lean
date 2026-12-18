import FiberUpdate

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

/-- A test may depend on the observed bin as well as the translated state.
    Only its sections need to be measurable, since there are finitely many
    measurable report fibers. No bin needs to have positive probability. -/
theorem fiber_sum {κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (d : Reading m κ) {a b : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hp : Measurable ψ) (hi : Integrable ψ) (hn : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, x ∉ Set.Icc a b → ψ x = 0)
    (hm : m = volume.withDensity (fun x => ENNReal.ofReal (ψ x)))
    {f : ℝ → ℝ} {H : ℝ → ℝ → ℝ} (hf : Measurable f) (hj : Integrable f)
    (hh : ∀ v, Measurable (H v)) {B : ℝ} (hb : ∀ v x, |H v x| ≤ B)
    (he : ∀ v w, d.g v = d.g w → H v = H w) :
    (∫ x, (∫ u, f u * H x (u+log x)) ∂m) =
      ∫ x, (∫ z, spread (logBin ψ (fun j => {v | d.g v = j}) (d.g x)) f z * H x z) ∂m := by
  let E := fun i => {x | d.g x = i}
  let L := fun x => ∫ u, f u * H x (u+log x)
  let R := fun x => ∫ z, spread (logBin ψ E (d.g x)) f z * H x z
  have hpart (i) (hi' : i ∈ d.T) :
      IntegrableOn L (E i) m ∧ IntegrableOn R (E i) m ∧
        (∫ x in E i, L x ∂m) = ∫ x in E i, R x ∂m := by
    rcases (E i).eq_empty_or_nonempty with h|⟨w,hw⟩
    · simp [h]
    have hE : MeasurableSet (E i) := d.ht i hi'
    have hwi : d.g w = i := hw
    let L' := fun x => ∫ u, f u * H w (u+log x)
    let c := ∫ z, spread (logBin ψ E i) f z * H w z
    have hL : Set.EqOn L L' (E i) := by
      intro x hx
      unfold L L'
      rw [he x w (Eq.trans hx hwi.symm)]
    have hR : Set.EqOn R (fun _ => c) (E i) := by
      intro x hx
      unfold R c
      rw [he x w (Eq.trans hx hwi.symm),show d.g x = i from hx]
    have hmL : Measurable L' := by
      have h : Measurable fun z : ℝ × ℝ => f z.2 * H w (z.2+log z.1) :=
        (hf.comp measurable_snd).mul ((hh w).comp
          (measurable_snd.add (Real.measurable_log.comp measurable_fst)))
      exact h.stronglyMeasurable.integral_prod_right'.measurable
    have hiL : Integrable L' m := by
      refine (integrable_const ((∫ u, ‖f u‖) * B)).mono' hmL.aestronglyMeasurable ?_
      filter_upwards with x
      unfold L'
      rw [← integral_mul_const]
      apply norm_integral_le_of_norm_le (hj.norm.mul_const B)
      filter_upwards with u
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb w _) (norm_nonneg _)
    refine ⟨hiL.integrableOn.congr_fun hL.symm hE,
      (integrable_const c).integrableOn.congr_fun hR.symm hE,?_⟩
    rw [setIntegral_congr_fun hE hL,setIntegral_congr_fun hE hR,setIntegral_const,smul_eq_mul]
    exact fiber_update ha hp hi hn hs hm hE hf hj (hh w) (hb w)
  have hd : Set.PairwiseDisjoint (↑d.T) E := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hx hy => hij (Eq.trans (Eq.symm hx) hy)
  have hu : (⋃ i ∈ d.T, E i) = Set.univ := by
    apply Set.eq_univ_of_forall
    exact fun x => Set.mem_iUnion₂.mpr ⟨d.g x,d.hg x,rfl⟩
  have h₁ := integral_biUnion_finset d.T d.ht hd (fun i h => (hpart i h).1)
  have h₂ := integral_biUnion_finset d.T d.ht hd (fun i h => (hpart i h).2.1)
  change (∫ x in ⋃ i ∈ d.T, E i, L x ∂m) = _ at h₁
  change (∫ x in ⋃ i ∈ d.T, E i, R x ∂m) = _ at h₂
  rw [hu,setIntegral_univ] at h₁ h₂
  exact h₁.trans ((sum_congr rfl fun i h => (hpart i h).2.2).trans h₂.symm)

end Irregular
