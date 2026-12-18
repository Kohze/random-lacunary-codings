import StreamBlock

open MeasureTheory Finset
noncomputable section
namespace Irregular

variable {A : Type*} [MeasurableSpace A] {s n : ℕ} {hsn : s ≤ n} {r : ℤ}

private theorem class_output_bounds (p : ClassPath A hsn r) :
    let H := classOutput p.f p.L s n p.V p.B p.E p.x
    Measurable H ∧ ∀ u, 0 ≤ H u ∧ H u ≤ p.D ^ (Icc s n).card * p.f u := by
  intro H
  have hd : 0 ≤ p.D :=
    let h := p.hn 0 s (mem_Icc.mpr ⟨le_rfl,hsn⟩) (p.x s)
    h.1.trans h.2
  refine ⟨((cut_measurable p.hfm p.hl s n (budgetCap p.V p.B)).indicator p.hme).comp
    measurable_prodMk_right,?_⟩
  intro u
  have hz := mul_nonneg (pow_nonneg hd (Icc s n).card) (p.hf u)
  unfold H classOutput cutDensity
  by_cases he : (u,p.x) ∈ p.E
  · rw [Set.indicator_of_mem he]
    by_cases ht : (u,p.x) ∈ survived p.L s n (budgetCap p.V p.B)
    · rw [Set.indicator_of_mem ht,mul_comm (p.D ^ (Icc s n).card)]
      unfold through testLikelihood
      have hl := fun i hi => p.hn u i hi (p.x i)
      refine ⟨mul_nonneg (p.hf u) (prod_nonneg fun i hi => (hl i hi).1),
        mul_le_mul_of_nonneg_left ?_ (p.hf u)⟩
      rw [← prod_const]
      exact prod_le_prod₀ (fun i hi => (hl i hi).1) (fun i hi => (hl i hi).2)
    rw [Set.indicator_of_notMem ht]
    exact ⟨le_rfl,hz⟩
  rw [Set.indicator_of_notMem he]
  exact ⟨le_rfl,hz⟩

/-- A deterministic bound for a fixed word and class. It requires no
    support limit, and includes reset kernels of mass zero. -/
theorem spread_crude (p : ClassPath A hsn r) (hk : Integrable p.K)
    (hm : (∫ v, p.K v) ≤ 1) :
    let g := fun z => ({p with z := z}).output
    Integrable (fun z => g z ^ 2) ∧
      (∫ z, g z ^ 2) ≤ (p.D ^ (Icc s n).card)^2 * ∫ u, p.f u ^ 2 := by
  intro g
  let H := classOutput p.f p.L s n p.V p.B p.E p.x
  let T := p.D ^ (Icc s n).card
  obtain ⟨hH,hb⟩ := class_output_bounds p
  have he (u) : H u ^ 2 ≤ T^2 * p.f u^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hb u).1 (hb u).2 2
  have hi := p.hf₂.const_mul (T^2)
  have h₂ : Integrable (fun u => H u ^ 2) := by
    refine hi.mono' (hH.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact he u
  obtain ⟨hg,hle⟩ := spread_square_bound p.hk p.hkm p.hk₂ hk hm hH h₂
  refine ⟨hg,hle.trans ?_⟩
  rw [← integral_const_mul]
  exact integral_mono h₂ hi he

/-- Each terminal class gives a valid input for the next block. The
    convolution adds the two support radii pointwise, including endpoints. -/
theorem spread_transition (p : ClassPath A hsn r) (hk : Integrable p.K)
    (hm : (∫ v, p.K v) ≤ 1) {R C : ℝ}
    (hf : ∀ u, u ∉ Set.Icc (-R) R → p.f u = 0)
    (hs : ∀ u, u ∉ Set.Icc (-C) C → p.K u = 0) :
    let g := fun z => ({p with z := z}).output
    (∀ z, 0 ≤ g z) ∧ Measurable g ∧ Integrable (fun z => g z ^ 2) ∧
      (∀ z, z ∉ Set.Icc (-(R+C)) (R+C) → g z = 0) := by
  intro g
  let H := classOutput p.f p.L s n p.V p.B p.E p.x
  obtain ⟨hH,hb⟩ := class_output_bounds p
  have hm' : Measurable fun v : ℝ × ℝ => p.K (v.1-v.2) * H v.2 :=
    (p.hkm.comp (measurable_fst.sub measurable_snd)).mul (hH.comp measurable_snd)
  refine ⟨fun z => ({p with z := z}).output_level.1,
    hm'.stronglyMeasurable.integral_prod_right'.measurable,(spread_crude p hk hm).1,?_⟩
  intro z hz
  have he : (fun u => p.K (z-u) * H u) = fun _ => 0 := by
    funext u
    by_cases hu : u ∈ Set.Icc (-R) R
    · have h : z-u ∉ Set.Icc (-C) C := by
        intro h
        exact hz ⟨by linarith [hu.1,h.1],by linarith [hu.2,h.2]⟩
      rw [hs _ h,zero_mul]
    obtain ⟨h₁,h₂⟩ := hb u
    rw [hf u hu,mul_zero] at h₂
    rw [show H u = 0 from le_antisymm h₂ h₁,mul_zero]
  change (∫ u, p.K (z-u) * H u) = 0
  rw [he,integral_zero]

end Irregular
