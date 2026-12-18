import PieceChance
import PieceGrid
import DriftBudget
import StreamPaths

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

/-- A masked observation clock advances by at most one per physical step. -/
theorem observationCount_gap (O : Set ℕ) (i j : ℕ) (hij : i ≤ j) :
    observationCount O i ≤ observationCount O j ∧
    observationCount O j - observationCount O i ≤ j - i := by
  classical
  let A := fun n : ℕ => (Icc 1 n).filter fun k => k ∈ O
  have h : A i ⊆ A j := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h₁).1,(mem_Icc.mp h₁).2.trans hij⟩,h₂⟩
  have h' : A j \ A i ⊆ Ioc i j := by
    intro k hk
    obtain ⟨hj,hi⟩ := mem_sdiff.mp hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    refine mem_Ioc.mpr ⟨lt_of_not_ge ?_,(mem_Icc.mp h₁).2⟩
    exact fun hk' => hi (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h₁).1,hk'⟩,h₂⟩)
  have hc := card_le_card h'
  rw [card_sdiff_of_subset h, Nat.card_Ioc] at hc
  exact ⟨observationCount_mono O hij,hc⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}

theorem streamWalk_increment_law (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    (z i j : ℕ) (hij : i ≤ j) :
    HasLaw (fun ω => streamWalk z (fun k => X k ω) j - streamWalk z (fun k => X k ω) i)
      (gaussianReal 0 ((j-i : ℕ) : NNReal)) μ := by
  have he : Function.Injective (fun k : ℕ => 2*k + z) := by
    intro k l h
    dsimp at h
    omega
  have hg := iid_gaussian_sum (X := fun k => X (2*k + z)) (fun k => hm _)
    (hi.precomp he) (fun k => hl _) (Ico i j)
  have heq : (fun ω => streamWalk z (fun k => X k ω) j - streamWalk z (fun k => X k ω) i) =
      ∑ k ∈ Ico i j, X (2*k+z) := by
    funext ω
    rw [Finset.sum_apply, sum_Ico_eq_sub _ hij]
    rfl
  rw [heq]
  rwa [Nat.card_Ico] at hg

/-- The piecewise Gaussian oscillation bound applies to the physical clock
    and to any observation clock, including clocks with empty pieces. -/
theorem piece_walk_fluctuation (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    (z : ℕ) (N : ℕ → ℕ) (hN : ∀ i j, i ≤ j → N i ≤ N j ∧ N j - N i ≤ j - i) :
    ∀ᵐ ω ∂μ, ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, 2^l ≤ t → t ≤ 2^(l+1) →
      |oscillation (fun k => streamWalk z (fun i => X i ω) (N k)) l t| ≤
        ((l:ℝ)+1)*2^((l:ℝ)*(17/40)) := by
  let A := fun l t ω => oscillation (fun k => streamWalk z (fun i => X i ω) (N k)) l t
  let v := fun l t => ((N t - N (pieceBase l t) : ℕ) : NNReal)
  have hv (l t : ℕ) (ht : 2^l ≤ t) (_ : t ≤ 2^(l+1)) :
      (v l t : ℝ) ≤ 2 * (2:ℝ)^((l:ℝ)*(17/20)) := by
    obtain ⟨_,hb,hw⟩ := piece_base_bounds ht
    have hg := (hN _ _ hb).2.trans hw.le
    refine le_trans ?_ (piece_length_bounds l).2
    unfold v
    rw [NNReal.coe_natCast]
    exact_mod_cast hg
  have hlaw (l t : ℕ) (ht : 2^l ≤ t) (_ : t ≤ 2^(l+1)) :
      HasLaw (A l t) (gaussianReal 0 (v l t)) μ :=
    streamWalk_increment_law hm hi hl z _ _ (hN _ _ (piece_base_bounds ht).2.1).1
  simpa only [one_mul] using
    piece_chance_gaussian μ A v zero_lt_one (by norm_num : (0:ℝ) < 2) hv hlaw

end Irregular
