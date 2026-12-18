import StreamPaths

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}

/-- Removing the odd coordinates of the fresh segment leaves every even
    information increment unchanged, including zero-length increments. -/
theorem walk_increment_law (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) (t w i j : ℕ) (hij : i ≤ j) :
    HasLaw (fun x => streamWalk 0 x j - streamWalk 0 x i)
      (gaussianReal 0 ((j-i : ℕ) : NNReal)) (μ.map (residual X (walkKeep 0 t w))) := by
  have he : Function.Injective (fun k : ℕ => 2*k) := by
    intro k l h
    dsimp at h
    omega
  have hg := iid_gaussian_sum (X := fun k => X (2*k)) (fun k => hm _)
    (hi.precomp he) (fun k => hl _) (Ico i j)
  rw [Nat.card_Ico] at hg
  have hb : Measurable (fun x => streamWalk 0 x j - streamWalk 0 x i) :=
    (measurable_stream_walk 0 j).sub (measurable_stream_walk 0 i)
  refine ⟨hb.aemeasurable, ?_⟩
  rw [Measure.map_map hb (measurable_residual hm _)]
  have heq : (fun x => streamWalk 0 x j - streamWalk 0 x i) ∘ residual X (walkKeep 0 t w) =
      ∑ k ∈ Ico i j, X (2*k) := by
    funext ω
    rw [Function.comp_apply, Finset.sum_apply]
    unfold streamWalk
    rw [← sum_Ico_eq_sub _ hij]
    apply sum_congr rfl
    intro k _
    have hk : 2*k ∈ walkKeep 0 t w :=
      ⟨by omega, fun h => by rw [mem_freshSet] at h; omega⟩
    simp [residual, hk]
  rw [heq]
  exact hg.map_eq

end Irregular
