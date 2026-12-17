import ResidueEpochs

/-! Independence of events determined by disjoint blocks of random increments. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Lacunary

variable {Ω ι β : Type*} [mΩ : MeasurableSpace Ω] [mβ : MeasurableSpace β]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Every finite intersection factors, since the increments of each new event
are disjoint from the union of the blocks of all the preceding events. -/
theorem independent_block_events (X : ι → Ω → β) (hX : ∀ t, Measurable (X t))
    (hi : iIndepFun X μ) (B : ℕ → Set ι) (G : ℕ → Set Ω)
    (hg : ∀ i, MeasurableSet[⨆ t ∈ B i, mβ.comap (X t)] (G i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) :
    iIndepSet G μ := by
  let M (t : ι) := mβ.comap (X t)
  have hM (t : ι) : M t ≤ mΩ := (hX t).comap_le
  have hm (i : ℕ) : MeasurableSet (G i) := by
    have hle : (⨆ t ∈ B i, M t) ≤ mΩ := iSup₂_le fun t _ => hM t
    exact hle _ (hg i)
  apply (iIndepSet_iff_meas_biInter hm).mpr
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    let T := ⋃ j ∈ s, B j
    have hdis : Disjoint (B i) T := by
      refine Set.disjoint_left.mpr fun t ht ht' => ?_
      obtain ⟨j, hj, hjt⟩ := Set.mem_iUnion₂.mp ht'
      have hne : i ≠ j := fun h => his (h.symm ▸ hj)
      exact Set.disjoint_left.mp (hd hne) ht hjt
    have hmT : MeasurableSet[⨆ t ∈ T, M t] (⋂ j ∈ s, G j) := by
      apply s.measurableSet_biInter
      intro j hj
      have hle : (⨆ t ∈ B j, M t) ≤ (⨆ t ∈ T, M t) := by
        refine iSup₂_le fun t ht => ?_
        have htT : t ∈ T := Set.mem_iUnion₂.mpr ⟨j, hj, ht⟩
        exact le_iSup_of_le t (le_iSup_of_le htT le_rfl)
      exact hle _ (hg j)
    have h : iIndep M μ := (iIndepFun_iff_iIndep _ _ _).mp hi
    rw [Finset.set_biInter_insert, Finset.prod_insert his, ← ih]
    exact (Indep_iff _ _ μ).mp (indep_iSup_of_disjoint hM h hdis) _ _ (hg i) hmT

/-- The independence assumption of `infinitely_many_residue_epochs` follows
from disjointness within residues. A single increment can be a pair. -/
theorem independent_residue_epochs (n : ℕ → ℕ) (E : ℕ → ℕ → Set Ω)
    (X : ι → Ω → β) (hX : ∀ t, Measurable (X t)) (hi : iIndepFun X μ)
    (B : ℕ → Set ι) (hg : ∀ i, MeasurableSet[⨆ t ∈ B i, mβ.comap (X t)] (epoch n E i))
    {m : ℕ} (hd : ∀ a : Fin m, Pairwise (fun i j : ℕ =>
      Disjoint (B (i * m + a.val)) (B (j * m + a.val)))) :
    ∀ a : Fin m, iIndepSet (fun i => epoch n E (i * m + a.val)) μ :=
  fun a => independent_block_events μ X hX hi (fun i => B (i * m + a.val))
    _ (fun i => hg (i * m + a.val)) (hd a)

end Lacunary
