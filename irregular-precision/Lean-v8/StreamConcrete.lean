import StreamPaths
import StreamConstructor

open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular
variable {Ω : Type*} [MeasurableSpace Ω]

def walkMeasure (μ : Measure Ω) (X : ℕ → Ω → ℝ) (t w : ℕ) :=
  μ.map (residual X (walkKeep 0 t w))

variable {X : ℕ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem walkMeasure_prob (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : ∀ i, Measurable (X i)) (t w : ℕ) :
    IsProbabilityMeasure (walkMeasure μ X t w) :=
  residual_prob μ hm _

theorem keep_disjoint (R t w : ℕ) :
    Disjoint (walkKeep R t w) (freshSet t w : Set ℕ) :=
  Set.disjoint_left.mpr fun _ h h' => h.2 h'

private theorem fresh_nonempty (t w : ℕ) (hw : 0 < w) (hw' : w ≤ t) :
    (freshSet t w).Nonempty :=
  card_pos.mp (by rw [card_freshSet _ _ hw']; exact hw)

/-- The single-score law of the two interleaved walks, with the fresh
normal obtained from the actual odd increments. -/
theorem walk_marginal_law (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    (P : Calendar) (N : ℕ → ℕ) (I a τ : ℝ) (D : ℕ → ℝ)
    (t w : ℕ) (hw : 0 < w) (hw' : w ≤ t)
    (hp : ∀ k ∈ P.test.K, ∀ j ∈ (P.test.W k).times, j ≤ t-w)
    (ht : ∀ j ∈ P.test.J.times, t ≤ j)
    (A : Set ℝ) (hA : MeasurableSet A) :
    μ.real {ω | value P.test (walkTrace P N I a τ D (fun i => X i ω)) ∈ A} =
      ((walkMeasure μ X t w).prod (gaussianReal 0 1)).real
        {p : (ℕ → ℝ) × ℝ | value P.test (injectFresh P.test
          (walkTrace P N I a τ D p.1) ((τ * √(w:ℝ)) * p.2)) ∈ A} := by
  let _ := walkMeasure_prob μ hm t w
  have hu := stream_marginal_distribution hm hi hl (walkKeep 0 t w)
    (freshSet t w) (fresh_nonempty t w hw hw') (keep_disjoint _ _ _)
  refine stream_marginal_law P N I a (τ * √(w:ℝ))
    (fun ω => streamWalk 0 (fun i => X i ω))
    (fun ω j => D j + τ * streamWalk 1 (fun i => X i ω) j)
    t w (walkMeasure μ X t w) _ hu (streamWalk 0)
    (fun y j => D j + τ * streamWalk 1 y j) (measurable_stream_walk 0)
    (fun j => measurable_const.add (measurable_const.mul (measurable_stream_walk 1 j)))
    (by omega) hp ht ?_ A hA
  apply ae_of_all
  intro ω
  refine ⟨?_,?_,?_⟩
  · intro j
    simpa [streamPrefix] using info_walk_split X 0 t w (Nat.zero_le _) ω j
  · intro j hj
    have he := scale_walk_before X 0 t w (Nat.zero_le _) ω j hj
    simp [streamPrefix] at he
    rw [he]
  · intro j hj
    have he := scale_walk_after X 0 t w (Nat.zero_le _) hw hw' ω j hj
    simp [streamPrefix] at he
    rw [he]
    ring

/-- A pair of scores in the same iid sequence. The fresh interval
lies after all old axes. Its only effects on the tested scale path
are zero before the interval and a common translation afterwards. -/
def walkPair (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    (Q P : Calendar) (N : ℕ → ℕ) (I a τ : ℝ) (D : ℕ → ℝ)
    (R t w : ℕ) (hw : 0 < w) (hw' : w ≤ t) (hR : R ≤ t-w)
    (hN : ∀ j, N j ≤ j) (hd : ∀ j ∈ dates Q, j ≤ R)
    (hp : ∀ k ∈ P.test.K, ∀ j ∈ (P.test.W k).times, j ≤ t-w)
    (ht : ∀ j ∈ P.test.J.times, t ≤ j) :
    StreamPair μ (ℕ → ℝ)
      {ω | 0 < value Q.test (walkTrace Q N I a τ D (fun i => X i ω))}
      (fun ω => value P.test (walkTrace P N I a τ D (fun i => X i ω)))
      P N I a τ (τ * √(w:ℝ)) R := by
  let _ := residual_prob μ hm (walkKeep R t w)
  let e : Fin (2*R) → ℕ := Fin.val
  have hE (i : ℕ) (h : i ∈ Set.range e) : i < 2*R := by
    obtain ⟨j,rfl⟩ := h
    exact j.isLt
  have hEJ : Disjoint (Set.range e) (walkKeep R t w) :=
    Set.disjoint_left.mpr fun i h h' => not_lt_of_ge h'.1 (hE i h)
  have hEF : Disjoint (Set.range e) (freshSet t w : Set ℕ) := by
    apply Set.disjoint_left.mpr
    intro i h h'
    have h1 := hE i h
    have h2 := (mem_freshSet i t w).mp h'
    omega
  have hu := stream_pair_distribution hm hi hl e Fin.val_injective (walkKeep R t w)
    (freshSet t w) (fresh_nonempty t w hw hw') hEJ hEF (keep_disjoint _ _ _)
  refine streamPair_of_paths Q P N I a τ (τ * √(w:ℝ))
    (fun ω => streamWalk 0 (fun i => X i ω))
    (fun ω j => D j + τ * streamWalk 1 (fun i => X i ω) j)
    (fun _ => 0) D R t w (μ.map (residual X (walkKeep R t w))) _ hu
    (streamWalk 0) (fun y j => D j + τ * streamWalk 1 y j)
    (measurable_stream_walk 0)
    (fun j => measurable_const.add (measurable_const.mul (measurable_stream_walk 1 j)))
    (fun j hj => (hN j).trans (hd j hj)) hd hp ht ?_ ?_
  · apply ae_of_all
    intro ω
    constructor
    · intro j hj
      rw [zero_add]
      exact early_walk R 0 j (by norm_num) (fun i => X i ω) hj
    · intro j hj
      rw [early_walk R 1 j (by norm_num) (fun i => X i ω) hj]
  · apply ae_of_all
    intro ω
    refine ⟨info_walk_split X R t w hR ω,?_,?_⟩
    · intro j hj
      rw [scale_walk_before X R t w hR ω j hj,mul_add,← add_assoc]
    · intro j hj
      rw [scale_walk_after X R t w hR hw hw' ω j hj,mul_sub,mul_add,
        ← add_sub_assoc,← add_assoc,← mul_assoc]

end Irregular
