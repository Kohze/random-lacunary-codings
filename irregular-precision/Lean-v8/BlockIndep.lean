import BlockGaussian

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Irregular

private abbrev axisSpace (A : Set ℕ) : MeasurableSpace (ℕ → ℝ) :=
  ⨆ i ∈ A, MeasurableSpace.comap (canonicalAxis i) inferInstance

private theorem measurable_axis {A : Set ℕ} {i : ℕ} (hi : i ∈ A) :
    @Measurable (ℕ → ℝ) ℝ (axisSpace A) _ (fun x => x i) :=
  measurable_iff_comap_le.mpr (le_iSup₂
    (f := fun k (_ : k ∈ A) => MeasurableSpace.comap (canonicalAxis k) inferInstance) i hi)

private theorem measurable_axis_walk {A : Set ℕ} (z t : ℕ)
    (h : ∀ k < t, 2*k+z ∈ A) :
    @Measurable (ℕ → ℝ) ℝ (axisSpace A) _ (fun x => streamWalk z x t) := by
  let _ : MeasurableSpace (ℕ → ℝ) := axisSpace A
  unfold streamWalk
  exact Finset.measurable_fun_sum _ fun k hk => measurable_axis (h k (mem_range.mp hk))

private theorem measurable_axis_increment {A : Set ℕ} (z i j : ℕ) (hij : i ≤ j)
    (h : ∀ k ≥ i, 2*k+z ∈ A) :
    @Measurable (ℕ → ℝ) ℝ (axisSpace A) _
      (fun x => streamWalk z x j - streamWalk z x i) := by
  let _ : MeasurableSpace (ℕ → ℝ) := axisSpace A
  unfold streamWalk
  simp_rw [← sum_Ico_eq_sub _ hij]
  exact Finset.measurable_fun_sum _ fun k hk => measurable_axis (h k (mem_Ico.mp hk).1)

/-- The observed history at date i uses only even axes before N i and
    odd axes before i. Each remaining increment uses their complements,
    including when the information clock only starts at a later date. -/
theorem blockMotion_indep (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (hN : Monotone N)
    {i j : ℕ} (hij : i ≤ j) :
    IndepFun (fun ω (k : Fin (i+1)) => blockMotion N b a τ k.val ω)
      (fun ω => blockMotion N b a τ j ω - blockMotion N b a τ i ω) canonicalWalk := by
  let A : Set ℕ := {u | (u%2 = 0 ∧ u/2 < N i) ∨ (u%2 = 1 ∧ u/2 < i)}
  have hpast : @Measurable (ℕ → ℝ) (Fin (i+1) → ℝ) (axisSpace A) _
      (fun ω (k : Fin (i+1)) => blockMotion N b a τ k.val ω) := by
    let _ : MeasurableSpace (ℕ → ℝ) := axisSpace A
    apply Measurable.of_eval
    intro k
    have hk : k.val ≤ i := Nat.le_of_lt_succ k.isLt
    have he (t : ℕ) (ht : t ≤ i) := measurable_axis_walk (A := A) 0 (N t)
      (fun r hr => by
        have := hN ht
        exact Or.inl ⟨by omega,by omega⟩)
    have ho := measurable_axis_walk (A := A) 1 k.val
      (fun r hr => Or.inr ⟨by omega, by omega⟩)
    exact (measurable_const.mul ((he _ hk).sub (he _ ((min_le_right b _).trans hk)))).sub
      (measurable_const.mul ho)
  have hfuture : @Measurable (ℕ → ℝ) ℝ (axisSpace Aᶜ) _
      (fun ω => blockMotion N b a τ j ω - blockMotion N b a τ i ω) := by
    let _ : MeasurableSpace (ℕ → ℝ) := axisSpace Aᶜ
    simp_rw [blockMotion_sub N b a τ i j hij]
    have he := measurable_axis_increment (A := Aᶜ) 0 (N (max i (min b j))) (N j)
      (hN (max_le hij (min_le_right b j))) (fun r hr => by
        have := hN (le_max_left i (min b j))
        change ¬ ((_ ∧ _) ∨ (_ ∧ _))
        omega)
    have ho := measurable_axis_increment (A := Aᶜ) 1 i j hij (fun r hr => by
      change ¬ ((_ ∧ _) ∨ (_ ∧ _))
      omega)
    exact (measurable_const.mul he).sub (measurable_const.mul ho)
  have hind := indep_iSup_of_disjoint (fun k => (canonical_measurable k).comap_le)
    canonical_independent.iIndep (disjoint_compl_right (a := A))
  exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left hind hpast.comap_le) hfuture.comap_le)

end Irregular
