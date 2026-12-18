import PieceWalk
import CanonicalWalk

open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular

def blockMotion (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (t : ℕ) (x : ℕ → ℝ) :=
  a * (streamWalk 0 x (N t) - streamWalk 0 x (N (min b t))) - τ * streamWalk 1 x t

def blockVariance (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (t : ℕ) :=
  a^2 * ((N t : ℝ) - N (min b t)) + τ^2 * t

private lemma reset_increment (f : ℕ → ℝ) (b i j : ℕ) (h : i ≤ j) :
    (f j - f (min b j)) - (f i - f (min b i)) =
      f j - f (max i (min b j)) := by
  rcases le_total b i with hb|hb
  · rw [min_eq_left hb,min_eq_left (hb.trans h),max_eq_left hb]
    ring
  · rw [min_eq_right hb,max_eq_right (le_min hb h),sub_self,sub_zero]

theorem blockMotion_sub (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (i j : ℕ) (h : i ≤ j)
    (x : ℕ → ℝ) :
    blockMotion N b a τ j x - blockMotion N b a τ i x =
      a * (streamWalk 0 x (N j) - streamWalk 0 x (N (max i (min b j)))) -
      τ * (streamWalk 1 x j - streamWalk 1 x i) := by
  unfold blockMotion
  rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub,reset_increment (fun t => streamWalk 0 x (N t)) b i j h]

theorem blockVariance_sub (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (i j : ℕ) (h : i ≤ j) :
    blockVariance N b a τ j - blockVariance N b a τ i =
      a^2 * ((N j:ℝ) - N (max i (min b j))) + τ^2 * ((j:ℝ)-i) := by
  unfold blockVariance
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, reset_increment (fun t => (N t:ℝ)) b i j h]

theorem measurable_blockMotion (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (t : ℕ) :
    Measurable (blockMotion N b a τ t) :=
  (measurable_const.mul ((measurable_stream_walk 0 _).sub (measurable_stream_walk 0 _))).sub
    (measurable_const.mul (measurable_stream_walk 1 t))

theorem blockVariance_mono (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (hN : Monotone N) :
    Monotone (blockVariance N b a τ) := by
  intro i j hij
  apply sub_nonneg.mp
  rw [blockVariance_sub N b a τ i j hij]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
    (Nat.cast_le.mpr (hN (max_le hij (min_le_right _ _))))))
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hij)))

theorem blockVariance_pos (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (hN : Monotone N)
    (hτ : 0 < τ) (t : ℕ) (ht : 0 < t) :
    0 < blockVariance N b a τ t :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
    (Nat.cast_le.mpr (hN (min_le_right b t))))) (by positivity)

private abbrev paritySpace (z : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  ⨆ i ∈ Set.range (fun k : ℕ => 2*k+z),
    MeasurableSpace.comap (canonicalAxis i) inferInstance

private lemma parity_walk (z t : ℕ) :
    @Measurable (ℕ → ℝ) ℝ (paritySpace z) _ (fun x => streamWalk z x t) := by
  unfold streamWalk
  apply Finset.measurable_fun_sum
  intro k _
  apply measurable_iff_comap_le.mpr
  exact le_iSup₂ (f := fun i (_ : i ∈ Set.range (fun n : ℕ => 2*n+z)) =>
    MeasurableSpace.comap (canonicalAxis i) inferInstance) (2*k+z) ⟨k,rfl⟩

private lemma block_independent (i j m n : ℕ) :
    IndepFun (fun x => streamWalk 0 x n - streamWalk 0 x m)
      (fun x => streamWalk 1 x j - streamWalk 1 x i) canonicalWalk := by
  have hd : Disjoint (Set.range (fun k : ℕ => 2*k+0)) (Set.range (fun k : ℕ => 2*k+1)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨k,rfl⟩ ⟨l,h⟩
    dsimp at h
    omega
  have h := indep_iSup_of_disjoint (fun k => (canonical_measurable k).comap_le)
    canonical_independent.iIndep hd
  exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left h ((parity_walk 0 n).sub (parity_walk 0 m)).comap_le)
    ((parity_walk 1 j).sub (parity_walk 1 i)).comap_le)

/-- The new information and scale increments may have different time
lengths. Each is a sum over one parity of the independent axes. -/
theorem blockMotion_increment_law (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (hN : Monotone N)
    (i j : ℕ) (hij : i ≤ j) :
    HasLaw (fun x => blockMotion N b a τ j x - blockMotion N b a τ i x)
      (gaussianReal 0 (blockVariance N b a τ j - blockVariance N b a τ i).toNNReal)
      canonicalWalk := by
  let m := N (max i (min b j))
  let n := N j
  have hmn : m ≤ n := hN (max_le hij (min_le_right _ _))
  let U := fun x => streamWalk 0 x n - streamWalk 0 x m
  let V := fun x => streamWalk 1 x j - streamWalk 1 x i
  have hU : HasLaw U (gaussianReal 0 ((n-m : ℕ) : NNReal)) canonicalWalk :=
    streamWalk_increment_law canonical_measurable canonical_independent canonical_law 0 m n hmn
  have hV : HasLaw V (gaussianReal 0 ((j-i : ℕ) : NNReal)) canonicalWalk :=
    streamWalk_increment_law canonical_measurable canonical_independent canonical_law 1 i j hij
  have h₁ := gaussianReal_const_mul hU a
  have h₂ := gaussianReal_const_mul hV (-τ)
  have hi : IndepFun (fun x => a * U x) (fun x => -τ * V x) canonicalWalk :=
    (block_independent i j m n).comp (φ := fun y => a*y) (ψ := fun y => -τ*y)
      (measurable_const.mul measurable_id') (measurable_const.mul measurable_id')
  have hm := gaussianReal_add_gaussianReal_of_indepFun hi h₁ h₂
  have he : NNReal.mk (a^2) (sq_nonneg _) * ((n-m : ℕ) : NNReal) +
      NNReal.mk ((-τ)^2) (sq_nonneg _) * ((j-i : ℕ) : NNReal) =
      (blockVariance N b a τ j - blockVariance N b a τ i).toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (blockVariance_mono N b a τ hN hij)),
      blockVariance_sub N b a τ i j hij, NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul,
      NNReal.coe_mk,NNReal.coe_mk,neg_sq,NNReal.coe_natCast,NNReal.coe_natCast,
      Nat.cast_sub hmn,Nat.cast_sub hij]
  rw [mul_zero,mul_zero,zero_add,he] at hm
  have hf : (fun x => blockMotion N b a τ j x - blockMotion N b a τ i x) =
      (fun x => a * U x) + (fun x => -τ * V x) := by
    funext x
    rw [blockMotion_sub N b a τ i j hij,Pi.add_apply,neg_mul,← sub_eq_add_neg]
  rw [hf]
  exact ⟨h₁.aemeasurable.add h₂.aemeasurable,hm⟩

theorem blockMotion_law (N : ℕ → ℕ) (b : ℕ) (a τ : ℝ) (hN : Monotone N) (t : ℕ) :
    HasLaw (blockMotion N b a τ t) (gaussianReal 0 (blockVariance N b a τ t).toNNReal)
      canonicalWalk := by
  have hm (x : ℕ → ℝ) : blockMotion N b a τ 0 x = 0 := by simp [blockMotion,streamWalk]
  have hv : blockVariance N b a τ 0 = 0 := by simp [blockVariance]
  simpa only [hm,hv,sub_zero] using blockMotion_increment_law N b a τ hN 0 t (Nat.zero_le _)

end Irregular
