import StreamLaw
import StreamSplit

open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular

def streamWalk (z : ℕ) (x : ℕ → ℝ) (t : ℕ) :=
  ∑ k ∈ range t, x (2*k+z)

def walkTrace (P : Calendar) (N : ℕ → ℕ) (I a τ : ℝ) (D x : ℕ → ℝ) :=
  clockTrace P N I a (streamWalk 0 x) (fun t => D t + τ * streamWalk 1 x t)

theorem measurable_stream_walk (z t : ℕ) : Measurable fun x => streamWalk z x t := by
  unfold streamWalk
  exact Finset.measurable_fun_sum _ (fun k _ => measurable_pi_apply _)

theorem measurable_walk_value (P : Calendar) (N : ℕ → ℕ) (I a τ : ℝ) (D : ℕ → ℝ) :
    Measurable fun x => value P.test (walkTrace P N I a τ D x) :=
  measurable_clock_value P N I a (streamWalk 0)
    (fun x t => D t + τ * streamWalk 1 x t) (measurable_stream_walk 0)
    (fun t => measurable_const.add (measurable_const.mul (measurable_stream_walk 1 t)))

def freshSet (t w : ℕ) := (Ico (t-w) t).image fun i => 2*i+1

def walkKeep (R t w : ℕ) := {i : ℕ | 2*R ≤ i ∧ i ∉ freshSet t w}

theorem mem_freshSet (i t w : ℕ) :
    i ∈ freshSet t w ↔ 2*(t-w) ≤ i ∧ i < 2*t ∧ i%2 = 1 := by
  simp only [freshSet,mem_image,mem_Ico]
  constructor
  · rintro ⟨k,h,rfl⟩
    omega
  · intro h
    exact ⟨i/2, by omega, by omega⟩

theorem card_freshSet (t w : ℕ) (hw : w ≤ t) : (freshSet t w).card = w := by
  unfold freshSet
  rw [card_image_of_injective _ (by intro a b h; dsimp at h; omega), Nat.card_Ico]
  omega

theorem prefix_eq_walk (R z j : ℕ) (hz : z < 2) (x : ℕ → ℝ) :
    streamPrefix z (fun i : Fin (2*R) => x i.val) j =
      ∑ k ∈ range j, if k < R then x (2*k+z) else 0 := by
  unfold streamPrefix
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun i _ => i.val/2) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter,mem_univ,true_and,mem_range] at *
    omega
  · intro a ha b hb hab
    simp only [mem_filter,mem_univ,true_and] at ha hb
    apply Fin.ext
    omega
  · intro k hk
    simp only [mem_filter,mem_range] at hk
    exact ⟨⟨2*k+z,by omega⟩,by simp only [mem_filter,mem_univ,true_and]; omega, by change (2*k+z)/2=k; omega⟩
  · intro i hi
    simp only [mem_filter,mem_univ,true_and] at hi
    exact congrArg x (by omega)

theorem early_walk (R z j : ℕ) (hz : z < 2) (x : ℕ → ℝ) (hj : j ≤ R) :
    streamWalk z x j = streamPrefix z (fun i : Fin (2*R) => x i.val) j := by
  rw [prefix_eq_walk _ _ _ hz]
  exact sum_congr rfl fun k hk => (ite_eq_left ((mem_range.mp hk).trans_le hj)).symm

variable {Ω : Type*} (X : ℕ → Ω → ℝ)

theorem walk_partition (R t w : ℕ) (hR : R ≤ t-w) (ω : Ω)
    (z j : ℕ) (hz : z < 2) :
    streamWalk z (fun i => X i ω) j =
      streamWalk z (residual X (walkKeep R t w) ω) j +
      streamPrefix z (fun i : Fin (2*R) => X i.val ω) j +
      ∑ k ∈ range j, if 2*k+z ∈ freshSet t w then X (2*k+z) ω else 0 := by
  rw [prefix_eq_walk R z j hz (fun i => X i ω)]
  unfold streamWalk
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have hi : 2*k+z ∈ walkKeep R t w ↔ 2*R ≤ 2*k+z ∧ 2*k+z ∉ freshSet t w := Iff.rfl
  by_cases h : 2*k+z ∈ freshSet t w
  · have hl := (mem_freshSet _ _ _).mp h
    simp [residual,hi,h,show ¬ k < R by omega]
  · by_cases hk : k < R
    · simp [residual,hi,h,hk,show ¬ 2*R ≤ 2*k+z by omega]
    · simp [residual,hi,h,hk,show 2*R ≤ 2*k+z by omega]

theorem info_walk_split (R t w : ℕ) (hR : R ≤ t-w) (ω : Ω) (j : ℕ) :
    streamWalk 0 (fun i => X i ω) j =
      streamWalk 0 (residual X (walkKeep R t w) ω) j +
      streamPrefix 0 (fun i : Fin (2*R) => X i.val ω) j := by
  rw [walk_partition X R t w hR ω 0 j (by norm_num)]
  suffices (∑ k ∈ range j, if 2*k+0 ∈ freshSet t w then X (2*k+0) ω else 0) = 0 by
    rw [this,add_zero]
  apply sum_eq_zero
  intro k _
  exact ite_eq_right (by rw [mem_freshSet]; omega)

theorem scale_walk_before (R t w : ℕ) (hR : R ≤ t-w) (ω : Ω) (j : ℕ) (hj : j ≤ t-w) :
    streamWalk 1 (fun i => X i ω) j =
      streamWalk 1 (residual X (walkKeep R t w) ω) j +
      streamPrefix 1 (fun i : Fin (2*R) => X i.val ω) j := by
  rw [walk_partition X R t w hR ω 1 j (by norm_num)]
  suffices (∑ k ∈ range j, if 2*k+1 ∈ freshSet t w then X (2*k+1) ω else 0) = 0 by
    rw [this,add_zero]
  apply sum_eq_zero
  intro k hk
  rw [mem_range] at hk
  exact ite_eq_right (by rw [mem_freshSet]; omega)

theorem scale_walk_after (R t w : ℕ) (hR : R ≤ t-w) (hw : 0 < w) (hw' : w ≤ t)
    (ω : Ω) (j : ℕ) (hj : t ≤ j) :
    streamWalk 1 (fun i => X i ω) j =
      streamWalk 1 (residual X (walkKeep R t w) ω) j +
      streamPrefix 1 (fun i : Fin (2*R) => X i.val ω) j -
      √(w : ℝ) * freshNormal X (freshSet t w) ω := by
  rw [walk_partition X R t w hR ω 1 j (by norm_num)]
  have he : (∑ k ∈ range j, if 2*k+1 ∈ freshSet t w then X (2*k+1) ω else 0) =
      ∑ i ∈ freshSet t w, X i ω := by
    rw [← sum_filter]
    refine sum_bij (fun k _ => 2*k+1) (fun k hk => (mem_filter.mp hk).2) ?_ ?_ (fun _ _ => rfl)
    · intro k _ l _ h
      omega
    · intro i hi
      have h := (mem_freshSet _ _ _).mp hi
      refine ⟨i/2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
      rw [mem_freshSet]
      omega
  rw [he,freshNormal,card_freshSet _ _ hw']
  have hp : 0 < √(w : ℝ) := by positivity
  field_simp
  ring

end Irregular
