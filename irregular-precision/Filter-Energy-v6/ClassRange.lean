import ClassSpread

open Real Finset
noncomputable section
namespace Irregular

/-- A deterministic class range independent of the incoming coordinate,
    the realized word and the budget. -/
def classRange (n : ℕ) (C D : ℝ) : Finset ℤ :=
  let N : ℤ := ⌈((n+1:ℕ):ℝ)*C+D⌉
  Icc (-N) N

variable {A : Type*} {s n : ℕ}

/-- The signed integer assigned by finalClass fits in classRange.
    The formal logarithm of zero is zero, and there is no division by a
    likelihood or conditioning on a nonzero product. -/
theorem class_index_mem (hsn : s ≤ n) (L : ℝ → ℕ → A → ℝ) (V : ℕ → ℝ)
    (G : ℝ) (u : ℝ) (x : ℕ → A) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hG : 0 ≤ G) (hl : ∀ i ∈ Icc s n, |log (L u i (x i))| ≤ C)
    (hv : ∀ i ∈ Icc s n, |V i| ≤ D) :
    ⌈(Icc s n).sup' (nonempty_Icc.mpr hsn) (fun j =>
      (∑ i ∈ Icc s j, log (L u i (x i))) - max (V j-G) 0)⌉ ∈ classRange n C D := by
  let w := fun j => (∑ i ∈ Icc s j, log (L u i (x i))) - max (V j-G) 0
  obtain ⟨j,hj,he⟩ := exists_mem_eq_sup' (nonempty_Icc.mpr hsn) w
  have hcard : ((Icc s j).card:ℝ) ≤ ((n+1:ℕ):ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (Nat.sub_le (j+1) s).trans (Nat.succ_le_succ (mem_Icc.mp hj).2)
  have hs : |∑ i ∈ Icc s j, log (L u i (x i))| ≤ ((n+1:ℕ):ℝ)*C := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i hi =>
      hl i (Icc_subset_Icc le_rfl (mem_Icc.mp hj).2 hi))).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hC
  have hv' : max (V j-G) 0 ≤ D :=
    max_le ((sub_le_self _ hG).trans ((le_abs_self _).trans (hv j hj))) hD
  have hw : |w j| ≤ ((n+1:ℕ):ℝ)*C+D := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (le_max_right (V j-G) 0)]
    exact add_le_add hs hv'
  change ⌈(Icc s n).sup' (nonempty_Icc.mpr hsn) w⌉ ∈ classRange n C D
  rw [he,classRange,mem_Icc]
  refine ⟨?_,Int.ceil_mono (abs_le.mp hw).2⟩
  apply Int.cast_le (R:=ℝ) |>.mp
  rw [Int.cast_neg]
  exact (neg_le_neg (Int.le_ceil _)).trans ((abs_le.mp hw).1.trans (Int.le_ceil _))

/-- Exactly one final class selects the true capped output. This also
    applies to words whose likelihood product has already vanished. -/
theorem sum_classOutput (hsn : s ≤ n) (f : ℝ → ℝ) (L : ℝ → ℕ → A → ℝ)
    (V : ℕ → ℝ) (G B : ℝ) (u : ℝ) (x : ℕ → A) {C D : ℝ} (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hl : ∀ i ∈ Icc s n, |log (L u i (x i))| ≤ C)
    (hv : ∀ i ∈ Icc s n, |V i| ≤ D) :
    (∑ r ∈ classRange n C D, classOutput f L s n V B (finalClass L hsn V G r) x u) =
      cutDensity f L s n (budgetCap V B) (u,x) := by
  have h := class_index_mem hsn L V G u x hC hD hG hl hv
  rw [sum_eq_single_of_mem _ h]
  · exact Set.indicator_of_mem (show (u,x) ∈ finalClass L hsn V G _ from rfl) _
  intro r _ hr
  exact Set.indicator_of_notMem (show (u,x) ∉ finalClass L hsn V G r from Ne.symm hr) _

end Irregular
