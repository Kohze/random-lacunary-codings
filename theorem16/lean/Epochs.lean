import OverlappingWindows

/-! Independent epochs may contain overlapping windows with unequal weights. -/
open MeasureTheory ProbabilityTheory Set Real Filter
noncomputable section
namespace Lacunary

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def epoch (n : ℕ → ℕ) (E : ℕ → ℕ → Set Ω) (i : ℕ) := ⋃ j ∈ Finset.range (n i), E i j

/-- Almost sure success in infinitely many epochs. The divergence condition
says every tail contains finite subsums of arbitrarily large total weight. -/
theorem infinitely_many_epochs (n : ℕ → ℕ) (E : ℕ → ℕ → Set Ω) (b : ℕ → ℕ → ℝ)
    {A r : ℝ} (hA : 0 < A) (hr : 0 ≤ r) (hr' : r < 1)
    (hm : ∀ i j, j < n i → MeasurableSet (E i j))
    (hb : ∀ i j, j < n i → 0 ≤ b i j) (hl : ∀ i j, j < n i → b i j ≤ μ.real (E i j))
    (hp : ∀ i j k, j ≤ k → k < n i → μ.real (E i j ∩ E i k) ≤ A * b i j * r ^ (k-j))
    (hi : iIndepSet (fun i => (epoch n E i)ᶜ) μ)
    (hd : ∀ N : ℕ, ∀ B : ℝ, ∃ s : Finset ℕ, (∀ i ∈ s, N ≤ i) ∧
        B < ∑ i ∈ s, ∑ j ∈ Finset.range (n i), b i j) :
    ∀ᵐ x ∂μ, ∃ᶠ i in atTop, ∃ j < n i, x ∈ E i j := by
  let G := epoch n E
  let R := 2 * (A / (1-r))
  have hR : 0 < R := by unfold R; have := sub_pos.mpr hr'; positivity
  have hG (i : ℕ) : MeasurableSet (G i) := (Finset.range (n i)).measurableSet_biUnion
    fun j hj => hm i j (Finset.mem_range.mp hj)
  have he (i : ℕ) : ∑ j ∈ Finset.range (n i), b i j ≤ R * μ.real (G i) :=
    overlapping_windows μ (n i) (E i) (b i) hA hr hr' (hm i) (hb i) (hl i) (hp i)
  suffices hh : ∀ᵐ x ∂μ, ∀ N : ℕ, ∃ i ≥ N, x ∈ G i by
    filter_upwards [hh] with x hx
    apply frequently_atTop.mpr
    intro N
    obtain ⟨i,hi',hj⟩ := hx N
    obtain ⟨j,hj',hj''⟩ := mem_iUnion₂.mp hj
    exact ⟨i,hi',j,Finset.mem_range.mp hj',hj''⟩
  apply ae_all_iff.mpr
  intro N
  rw [ae_iff, ← measureReal_eq_zero_iff]
  let F := {x | ¬ ∃ i ≥ N, x ∈ G i}
  change μ.real F = 0
  by_contra hne
  have hf : 0 < μ.real F := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  obtain ⟨s,hs,hb'⟩ := hd N (R * (-log (μ.real F)))
  have ht : -log (μ.real F) < ∑ i ∈ s, μ.real (G i) := by
    apply lt_of_mul_lt_mul_left _ hR.le
    rw [Finset.mul_sum]
    exact hb'.trans_le (Finset.sum_le_sum fun i _ => he i)
  have hu : μ.real F ≤ exp (-(∑ i ∈ s, μ.real (G i))) := by
    have hsub : F ⊆ ⋂ i ∈ s, (G i)ᶜ := by
      intro x hx
      exact mem_iInter₂.mpr fun i h hx' => hx ⟨i,hs i h,hx'⟩
    refine (measureReal_mono hsub).trans ?_
    have hprod : μ.real (⋂ i ∈ s, (G i)ᶜ) = ∏ i ∈ s, μ.real (G i)ᶜ := by
      unfold Measure.real G
      rw [hi.meas_biInter s, ENNReal.toReal_prod]
    rw [hprod,← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
    intro i _
    rw [measureReal_compl (hG i),probReal_univ, sub_eq_neg_add]
    exact Real.add_one_le_exp _
  have hn := Real.exp_lt_exp.mpr (neg_lt.mpr ht)
  rw [Real.exp_log hf] at hn
  exact hn.not_ge hu

end Lacunary
