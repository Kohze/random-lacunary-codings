import FilterData

open MeasureTheory Finset
noncomputable section
namespace Irregular

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

private theorem tilt_point {p p' : Measure A} {L : A → ℝ} (hn : ∀ i, 0 ≤ L i)
    (h : p' = p.withDensity (fun a => ENNReal.ofReal (L a))) (a : A) :
    p'.real {a} = p.real {a} * L a := by
  rw [← setIntegral_one_eq_measureReal,h,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_of_countable L).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
      _ (measurableSet_singleton a), integral_singleton]
  rw [ENNReal.toReal_ofReal (hn a),smul_eq_mul,smul_eq_mul,mul_one]

/-- A finite product of likelihoods gives the exact tilted mass of any
    event determined by those dates, including cylinders of zero mass. -/
theorem letter_tilt (q q' : ℕ → Measure A)
    [∀ i, IsProbabilityMeasure (q i)] [∀ i, IsProbabilityMeasure (q' i)]
    (L : ℕ → A → ℝ) (hn : ∀ i a, 0 ≤ L i a)
    (hm : ∀ i, (∫ a, L i a ∂q i) = 1)
    (hQ : ∀ i, q' i = (q i).withDensity (fun a => ENNReal.ofReal (L i a)))
    (J : Finset ℕ) (E : Set (Letters A)) (he : MeasurableSet E)
    (hd : ∀ x y : Letters A, (∀ j ∈ J, x j = y j) → (x ∈ E ↔ y ∈ E)) :
    (Measure.infinitePi q').real E =
      ∫ y in E, ∏ j ∈ J, L j (y j) ∂Measure.infinitePi q := by
  classical
  have hi (i : ℕ) : Integrable (L i) (q i) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (hm i))
  have hj := (test_likelihood q J L (fun j _ => hn j)
    (fun j _ => hi j) (fun j _ => (hm j).le)).2.1
  unfold testLikelihood at hj
  let C (v : J → A) := E ∩ ⋂ i : J, {x : Letters A | x i = v i}
  have hc (v : J → A) : MeasurableSet (C v) :=
    he.inter (MeasurableSet.iInter fun i =>
      (measurableSet_singleton (v i)).preimage (measurable_pi_apply i.val))
  have hd' : Pairwise (fun v w => Disjoint (C v) (C w)) := by
    intro v w h
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact h (funext fun i => (show x i = v i from Set.mem_iInter.mp hx.2 i).symm.trans
      (Set.mem_iInter.mp hy.2 i))
  have heq : E = ⋃ v : J → A, C v := by
    ext x
    constructor
    · exact fun h => Set.mem_iUnion.mpr ⟨fun i => x i, h, Set.mem_iInter.mpr fun _ => rfl⟩
    intro h
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp h
    exact hv.1
  rw [← setIntegral_one_eq_measureReal,heq,
    integral_iUnion hc hd' (integrable_const (1:ℝ)).integrableOn,
    integral_iUnion hc hd' hj.integrableOn]
  apply tsum_congr
  intro v
  rcases (C v).eq_empty_or_nonempty with hv|⟨x,hx⟩
  · simp [hv]
  have hxy : C v = Set.pi (↑J) (fun i => {x i}) := by
    ext y
    change y ∈ C v ↔ ∀ j ∈ J, y j = x j
    constructor
    · intro hy j hj'
      let i : J := ⟨j,hj'⟩
      exact (show y j = v i from Set.mem_iInter.mp hy.2 i).trans
        (show x j = v i from Set.mem_iInter.mp hx.2 i).symm
    intro hy
    refine ⟨(hd y x hy).mpr hx.1, Set.mem_iInter.mpr fun i => ?_⟩
    exact (hy i i.property).trans (Set.mem_iInter.mp hx.2 i)
  have hk : (∫ y in C v, ∏ j ∈ J, L j (y j) ∂Measure.infinitePi q) =
      ∫ _y in C v, ∏ j ∈ J, L j (x j) ∂Measure.infinitePi q := by
    refine setIntegral_congr_fun (hc v) fun y hy => prod_congr rfl fun j hj' => ?_
    rw [hxy] at hy
    exact congrArg (L j) (hy j hj')
  rw [hk,setIntegral_one_eq_measureReal,setIntegral_const,smul_eq_mul,hxy]
  simp only [Measure.real, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (x i)),
    ENNReal.toReal_prod]
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => tilt_point (hn i) (hQ i) (x i)

end Irregular
