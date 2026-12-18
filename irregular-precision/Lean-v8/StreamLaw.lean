import Cube

open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular
variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open scoped Classical

def residual (X : ι → Ω → ℝ) (J : Set ι) (ω : Ω) (i : ι) :=
  if i ∈ J then X i ω else 0

def freshNormal (X : ι → Ω → ℝ) (F : Finset ι) (ω : Ω) :=
  -(∑ i ∈ F, X i ω) / √(F.card : ℝ)

variable {X : ι → Ω → ℝ}

theorem measurable_residual (hm : ∀ i, Measurable (X i)) (J : Set ι) :
    Measurable (residual X J) := by
  apply Measurable.of_eval
  intro i
  unfold residual
  by_cases hi : i ∈ J
  · simpa [hi] using hm i
  · simp only [ite_eq_right hi]
    exact measurable_const

theorem residual_prob (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : ∀ i, Measurable (X i)) (J : Set ι) :
    IsProbabilityMeasure (μ.map (residual X J)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_residual hm J).aemeasurable).mpr inferInstance

theorem iid_gaussian_sum (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) (F : Finset ι) :
    HasLaw (∑ i ∈ F, X i) (gaussianReal 0 (F.card : NNReal)) μ := by
  induction F using Finset.induction_on with
  | empty =>
    rw [sum_empty,card_empty,Nat.cast_zero,gaussianReal_zero_var,hasLaw_dirac_iff]
    exact Filter.EventuallyEq.rfl
  | @insert i F h ih =>
    rw [sum_insert h,card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
    have he := gaussianReal_add_gaussianReal_of_indepFun
      (hi.indepFun_finsetSum_of_notMem hm h).symm (hl i) ih
    rw [zero_add,add_comm (1 : NNReal)] at he
    exact ⟨((hl i).aemeasurable.add ih.aemeasurable),he⟩

theorem fresh_normal_law (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    (F : Finset ι) (hF : F.Nonempty) : HasLaw (freshNormal X F) (gaussianReal 0 1) μ := by
  have h := gaussianReal_div_const (gaussianReal_neg (iid_gaussian_sum hm hi hl F))
    (√(F.card : ℝ))
  have hp : (F.card : NNReal) ≠ 0 := by exact_mod_cast (card_pos.mpr hF).ne'
  have hv : NNReal.mk ((√(F.card : ℝ))^2) (sq_nonneg _) = (F.card : NNReal) := by
    ext
    simp [Real.sq_sqrt]
  rw [hv, div_self hp] at h
  unfold freshNormal
  simpa using h

private abbrev streamSpace (X : ι → Ω → ℝ) (A : Set ι) : MeasurableSpace Ω :=
  ⨆ i ∈ A, MeasurableSpace.comap (X i) inferInstance

omit mΩ in
private lemma streamSpace_measurable {A : Set ι} {i : ι} (h : i ∈ A) :
    @Measurable Ω ℝ (streamSpace X A) _ (X i) :=
  measurable_iff_comap_le.mpr (le_iSup₂ (f := fun i (_ : i ∈ A) => MeasurableSpace.comap (X i) inferInstance) i h)

omit mΩ in
private lemma residual_measurable_of_subset {A J : Set ι} (h : J ⊆ A) :
    @Measurable Ω (ι → ℝ) (streamSpace X A) _ (residual X J) := by
  let _ : MeasurableSpace Ω := streamSpace X A
  apply Measurable.of_eval
  intro i
  unfold residual
  by_cases hi : i ∈ J
  · simpa [hi] using streamSpace_measurable (X := X) (h hi)
  · simp only [ite_eq_right hi]
    exact measurable_const

omit [IsProbabilityMeasure μ] in
private lemma stream_independent {A J : Set ι} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hd : Disjoint A J)
    {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    {U : Ω → V} {Y : Ω → W}
    (hu : @Measurable Ω V (streamSpace X A) _ U)
    (hy : @Measurable Ω W (streamSpace X J) _ Y) :
    IndepFun U Y μ := by
  have h := indep_iSup_of_disjoint (fun i => (hm i).comap_le) hi.iIndep hd
  exact (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_right (indep_of_indep_of_le_left h hu.comap_le) hy.comap_le)

omit mΩ in
private lemma fresh_measurable (F : Finset ι) :
    @Measurable Ω ℝ (streamSpace X F) _ (freshNormal X F) := by
  unfold freshNormal
  apply Measurable.div_const
  apply Measurable.neg
  apply Finset.measurable_fun_sum
  intro i hi
  exact streamSpace_measurable hi

theorem stream_marginal_distribution (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    (J : Set ι) (F : Finset ι) (hF : F.Nonempty) (hd : Disjoint J (F : Set ι)) :
    HasLaw (fun ω => (residual X J ω, freshNormal X F ω))
      ((μ.map (residual X J)).prod (gaussianReal 0 1)) μ := by
  exact (stream_independent hm hi hd (residual_measurable_of_subset (Set.Subset.rfl))
    (fresh_measurable F)).hasLaw_prod ⟨(measurable_residual hm J).aemeasurable, rfl⟩
      (fresh_normal_law hm hi hl F hF)

/-- Any finite vector of old coordinates, a possibly infinite padded
residual, and a normalized fresh sum have the joint law required by
streamPair_of_paths. Only disjointness and the one-dimensional iid
assumptions on the underlying increments are used. -/
theorem stream_pair_distribution {n : ℕ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    (e : Fin n → ι) (he : Function.Injective e) (J : Set ι)
    (F : Finset ι) (hF : F.Nonempty)
    (hEJ : Disjoint (Set.range e) J) (hEF : Disjoint (Set.range e) (F : Set ι))
    (hJF : Disjoint J (F : Set ι)) :
    HasLaw (fun ω => ((fun j => X (e j) ω, residual X J ω), freshNormal X F ω))
      (((gaussianAxes n).prod (μ.map (residual X J))).prod (gaussianReal 0 1)) μ := by
  let E := fun ω j => X (e j) ω
  have hE (A : Set ι) (hA : Set.range e ⊆ A) :
      @Measurable Ω (Fin n → ℝ) (streamSpace X A) _ E := by
    let _ : MeasurableSpace Ω := streamSpace X A
    apply Measurable.of_eval
    intro i
    exact streamSpace_measurable (hA ⟨i,rfl⟩)
  have h1 : HasLaw E (gaussianAxes n) μ := (hi.precomp he).hasLaw_pi (fun j => hl (e j))
  have h2 : HasLaw (residual X J) (μ.map (residual X J)) μ :=
    ⟨(measurable_residual hm J).aemeasurable,rfl⟩
  have h12 := (stream_independent hm hi hEJ (hE _ Set.Subset.rfl)
    (residual_measurable_of_subset Set.Subset.rfl)).hasLaw_prod h1 h2
  exact (stream_independent hm hi (Set.disjoint_union_left.mpr ⟨hEF,hJF⟩)
    ((hE _ Set.subset_union_left).prodMk (residual_measurable_of_subset Set.subset_union_right))
    (fresh_measurable F)).hasLaw_prod h12 (fresh_normal_law hm hi hl F hF)

end Irregular
