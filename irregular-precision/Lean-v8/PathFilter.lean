import ConditionalComparison

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Irregular

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

/-- True paths not killed by a restarted cap in their first N dates. -/
def livePrefix (q : Resets) (F V : Ω → ℕ → ℝ) (m N : ℕ) :=
  {ω | ∀ k : ℕ, m ≤ k → ∀ t ∈ (blockWindow q k).times, t < q.s m + N →
    (∑ j ∈ Ico m k, roundedGain (blockWindow q j)
      (fun u => F ω u-F ω (q.s j-1)) (V ω) (q.g (lastDate q j+1))) +
      (F ω t-F ω (q.s k-1)-V ω t) ≤ -(t:ℝ)^(1/3:ℝ)}

omit [MeasurableSpace Ω] in
theorem dead_subset_discarded (q : Resets) (F V : Ω → ℕ → ℝ) (m N : ℕ) :
    (livePrefix q F V m N)ᶜ ⊆ discarded q F V m := by
  intro ω h
  by_contra hn
  apply h
  intro k hk t ht _
  exact le_of_not_gt fun hf => hn (discarded_of_tail_budget q F V hk ht hf)

/-- The same retained densities and innovations work simultaneously
    for every prefix event and every finite horizon. -/
def pathFilter (μ : Measure Ω) (q : Resets) (F V : Ω → ℕ → ℝ) (m : ℕ)
    (P : Measure (B × (ℕ → A))) (W : Ω → B × (ℕ → A)) (δ : ℕ → ℝ) : Prop :=
  ∃ H Z : ℕ → (B × (ℕ → A)) → ℝ,
    (∀ᵐ x ∂P, H 0 x = 1 ∧ ∀ n, 0 ≤ H n x ∧ H (n+1) x ≤ H n x + Z n x) ∧
    (∀ n, Integrable (H n) P ∧ Integrable (Z n) P ∧ (∫ x, |Z n x| ∂P) ≤ δ n) ∧
    ∀ n E, MeasurableSet E → (∀ b : B, ∀ x y : ℕ → A, (∀ i < n, x i = y i) →
        ((b,x) ∈ E ↔ (b,y) ∈ E)) →
      μ.real ((W ⁻¹' E) ∩ livePrefix q F V m n) = ∫ x in E, H n x ∂P

theorem retained_mass_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {H Z : ℕ → Ω → ℝ} {δ : ℕ → ℝ}
    (hp : ∀ᵐ x ∂P, H 0 x = 1 ∧ ∀ n, 0 ≤ H n x ∧ H (n+1) x ≤ H n x + Z n x)
    (hi : ∀ n, Integrable (H n) P ∧ Integrable (Z n) P ∧ (∫ x, |Z n x| ∂P) ≤ δ n)
    (n : ℕ) (E : Set Ω) :
    (∫ x in E, H n x ∂P) ≤ P.real E + ∑ i ∈ range n, δ i := by
  induction n with
  | zero =>
    rw [integral_congr_ae (ae_restrict_of_ae (hp.mono fun _ h => h.1) :
      H 0 =ᵐ[P.restrict E] fun _ => (1:ℝ)),setIntegral_const,smul_eq_mul]
    simp
  | succ n ih =>
    have hz := (hi n).2.1.abs
    refine (integral_mono_ae (hi (n+1)).1.integrableOn
      ((hi n).1.integrableOn.add hz.integrableOn)
      (ae_restrict_of_ae (hp.mono fun x h => (h.2 n).2.trans
        (add_le_add le_rfl (le_abs_self (Z n x)))))).trans ?_
    rw [integral_add' (hi n).1.integrableOn hz.integrableOn,sum_range_succ,← add_assoc]
    exact add_le_add ih ((setIntegral_le_integral hz
      (ae_of_all _ fun _ => abs_nonneg _)).trans (hi n).2.2)

/-- Pay only once for trajectories killed before the terminal horizon. -/
theorem path_filter_ineq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : Resets} {F V : Ω → ℕ → ℝ} {m : ℕ}
    {P : Measure (B × (ℕ → A))} [IsProbabilityMeasure P]
    {W : Ω → B × (ℕ → A)} (hw : Measurable W)
    {δ : ℕ → ℝ} {d : ℝ} (hd : ∀ n, ∑ i ∈ range n, δ i ≤ d)
    (h : pathFilter μ q F V m P W δ) (E : Set (B × (ℕ → A))) (he : finiteSideEvent E) :
    μ.map W E ≤ P E + ENNReal.ofReal (μ.real (discarded q F V m) + d) := by
  obtain ⟨H,Z,hp,hi,hr⟩ := h
  obtain ⟨hm,n,hn⟩ := he
  have hs : W ⁻¹' E ⊆ (W ⁻¹' E) ∩ livePrefix q F V m n ∪ discarded q F V m := by
    intro ω hω
    by_cases hl : ω ∈ livePrefix q F V m n
    · exact Or.inl ⟨hω,hl⟩
    exact Or.inr (dead_subset_discarded q F V m n hl)
  have hreal : μ.real (W ⁻¹' E) ≤ P.real E + (μ.real (discarded q F V m) + d) := by
    apply (measureReal_mono (μ:=μ) hs).trans
    apply (measureReal_union_le _ _).trans
    rw [hr n E hm hn]
    linarith only [retained_mass_bound hp hi n E,hd n]
  rw [Measure.map_apply hw hm,← ENNReal.ofReal_toReal (measure_ne_top μ (W ⁻¹' E))]
  exact (ENNReal.ofReal_le_ofReal hreal).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (le_of_eq (ENNReal.ofReal_toReal (measure_ne_top P E))) le_rfl))

end Irregular
