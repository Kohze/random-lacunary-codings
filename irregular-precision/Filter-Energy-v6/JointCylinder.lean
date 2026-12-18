import MaskedAC

open MeasureTheory Set MeasurableSpace
open scoped ENNReal symmDiff
noncomputable section
namespace Irregular

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Dependence on the side information is unrestricted. A single finite
    prefix of the letter stream suffices for all values of the side. -/
def finiteSideEvent (E : Set (B × (ℕ → A))) : Prop :=
  MeasurableSet E ∧ ∃ n : ℕ, ∀ b : B, ∀ x y : ℕ → A, (∀ i < n, x i = y i) →
    ((b,x) ∈ E ↔ (b,y) ∈ E)

theorem finiteSideEvent_ring :
    IsSetRing {E : Set (B × (ℕ → A)) | finiteSideEvent E} := by
  constructor
  · exact ⟨MeasurableSet.empty,0,fun _ _ _ _ => Iff.rfl⟩
  · rintro s t ⟨hs,n,hn⟩ ⟨ht,m,hm⟩
    refine ⟨hs.union ht,max n m,?_⟩
    intro b x y h
    exact or_congr (hn b x y (fun i hi => h i (hi.trans_le (le_max_left _ _))))
      (hm b x y (fun i hi => h i (hi.trans_le (le_max_right _ _))))
  · rintro s t ⟨hs,n,hn⟩ ⟨ht,m,hm⟩
    refine ⟨hs.diff ht,max n m,?_⟩
    intro b x y h
    exact and_congr (hn b x y (fun i hi => h i (hi.trans_le (le_max_left _ _))))
      (not_congr (hm b x y (fun i hi => h i (hi.trans_le (le_max_right _ _)))))

/-- The generated σ-field contains every side strip and every
    single-letter strip, so both product projections are measurable. -/
theorem finiteSideEvent_generate :
    generateFrom {E : Set (B × (ℕ → A)) | finiteSideEvent E} =
      inferInstanceAs (MeasurableSpace (B × (ℕ → A))) := by
  refine le_antisymm (generateFrom_le fun _ h => h.1) ?_
  let m := generateFrom {E : Set (B × (ℕ → A)) | finiteSideEvent E}
  have hb : @Measurable (B × (ℕ → A)) B m _ Prod.fst := by
    intro s hs
    apply measurableSet_generateFrom
    exact ⟨hs.preimage measurable_fst,0,fun _ _ _ _ => Iff.rfl⟩
  have ha : @Measurable (B × (ℕ → A)) (ℕ → A) m _ Prod.snd := by
    apply Measurable.of_eval
    intro i s hs
    apply measurableSet_generateFrom
    refine ⟨hs.preimage ((measurable_pi_apply i).comp measurable_snd),i+1,?_⟩
    intro b x y h
    change x i ∈ s ↔ y i ∈ s
    rw [h i (Nat.lt_succ_self _)]
  intro E hE
  exact (hb.prodMk ha) hE

private lemma side_sym_bound (Q : Measure (B × (ℕ → A))) (s t : Set (B × (ℕ → A))) :
    Q s ≤ Q t + Q (t ∆ s) := by
  refine le_trans (measure_mono ?_) (measure_union_le t (t ∆ s))
  intro x hx
  by_cases h : x ∈ t
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨hx,h⟩)

/-- Uniform comparison on finite prefixes extends without any increase
    of the error. Neither coordinate space needs to be countable. -/
theorem joint_cylinder_variation (Q P : Measure (B × (ℕ → A)))
    [IsFiniteMeasure Q] [IsFiniteMeasure P] (d : ℝ≥0∞)
    (h : ∀ E, finiteSideEvent E → Q E ≤ P E + d)
    (E : Set (B × (ℕ → A))) (he : MeasurableSet E) : Q E ≤ P E + d := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hc : ∃ D : Set (Set (B × (ℕ → A))), D.Countable ∧
      D ⊆ {s | finiteSideEvent s} ∧ (Q + P) (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ},countable_singleton _,singleton_subset_iff.mpr ?_,by simp⟩
    exact ⟨MeasurableSet.univ,0,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨t,ht,hu⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    finiteSideEvent_ring hc finiteSideEvent_generate.symm he (ENNReal.coe_pos.mpr hε)
  rw [Measure.add_apply] at hu
  have hp := side_sym_bound P t E
  rw [symmDiff_comm E t] at hp
  calc
    Q E ≤ Q t + Q (t ∆ E) := side_sym_bound Q E t
    _ ≤ (P E + P (t ∆ E) + d) + Q (t ∆ E) :=
      add_le_add_left ((h t ht).trans (add_le_add_left hp d)) _
    _ = P E + d + (Q (t ∆ E) + P (t ∆ E)) := by ac_rfl
    _ ≤ P E + d + ε := add_le_add_right hu.le _

end Irregular
