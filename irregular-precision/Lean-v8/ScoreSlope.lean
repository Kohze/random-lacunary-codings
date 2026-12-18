import Margins

open Finset Real
noncomputable section
namespace Irregular
variable {ι : Type*}

/-- Euclidean norm of a coordinate bound on a finite set of axes. -/
def slopeNorm (A : Finset ι) (d : ι → ℝ) := √(∑ a ∈ A, (d a)^2)

/-- The coordinate bound when all earlier profits and the terminal
observation use the same scale path. -/
def scoreSlope (K : Finset ℕ) (d : ℕ → ι → ℝ) (e : ι → ℝ) (a : ι) :=
  (∑ k ∈ K, d k a) + e a

theorem score_change_of_slopes (T : Test) (X Y : Trace)
    (d : ℕ → ι → ℝ) (e : ι → ℝ) (a : ι) (h : ℝ)
    (hF : ∀ k ∈ T.K, ∀ t ∈ (T.W k).times,
      |X.F k t - Y.F k t| + |X.S t - Y.S t| ≤ d k a * |h|)
    (hf : ∀ t ∈ T.J.times,
      |(X.f t - X.S t) - (Y.f t - Y.S t)| ≤ e a * |h|) :
    |value T X - value T Y| ≤ scoreSlope T.K d e a * |h| := by
  apply near_value
  refine ⟨fun k => d k a * |h|, e a * |h|, ?_, hF, hf⟩
  rw [scoreSlope, add_mul, sum_mul]

theorem slopeNorm_add (A : Finset ι) (d e : ι → ℝ) :
    slopeNorm A (fun a => d a + e a) ≤ slopeNorm A d + slopeNorm A e := by
  unfold slopeNorm
  rw [Real.sqrt_le_iff, add_sq, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  refine ⟨by positivity, ?_⟩
  have h := Real.sum_mul_le_sqrt_mul_sqrt A d e
  simp_rw [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
  linarith

theorem scoreSlope_triangle (A : Finset ι) (K : Finset ℕ)
    (d : ℕ → ι → ℝ) (e : ι → ℝ) :
    slopeNorm A (scoreSlope K d e) ≤ (∑ k ∈ K, slopeNorm A (d k)) + slopeNorm A e := by
  induction K using Finset.induction_on with
  | empty =>
    have he : scoreSlope ∅ d e = e := by funext a; simp [scoreSlope]
    rw [he, sum_empty, zero_add]
  | @insert k K hk ih =>
    have he : scoreSlope (insert k K) d e = fun a => d k a + scoreSlope K d e a := by
      funext a
      simp only [scoreSlope, sum_insert hk, add_assoc]
    rw [he, sum_insert hk, add_assoc]
    exact (slopeNorm_add _ _ _).trans (add_le_add le_rfl ih)

theorem slopeNorm_div (A : Finset ι) (d : ι → ℝ) {σ : ℝ} (hp : 0 < σ) :
    slopeNorm A (fun a => d a / σ) = slopeNorm A d / σ := by
  simp only [slopeNorm, div_pow, ← sum_div, Real.sqrt_div (by positivity : 0 ≤ ∑ a ∈ A, (d a)^2),
    Real.sqrt_sq hp.le]

/-- Sum a geometrically separated profile even for a sparse family of indices. -/
theorem geometric_profile_bound (K : Finset ℕ) (f : ℕ → ℝ) {r M : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hm : 0 ≤ M)
    (hsep : ∀ i ∈ K, ∀ k ∈ K, i < k → f i ≤ r * f k)
    (hub : ∀ k ∈ K, f k ≤ M) :
    ∑ k ∈ K, f k ≤ M/(1-r) := by
  induction K using Finset.strongInductionOn generalizing M with
  | _ K ih =>
    by_cases hK : K.Nonempty
    · let k := K.max' hK
      have hk : k ∈ K := max'_mem K hK
      have hs (i : ℕ) (hi : i ∈ K.erase k) : f i ≤ r*M := by
        have h := mem_erase.mp hi
        exact (hsep i h.2 k hk (lt_of_le_of_ne (le_max' K i h.2) h.1)).trans
          (mul_le_mul_of_nonneg_left (hub k hk) hr)
      have hsub := ih (K.erase k) (erase_ssubset hk) (mul_nonneg hr hm)
        (fun i hi j hj => hsep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)) hs
      rw [← sum_erase_add _ _ hk]
      refine (add_le_add hsub (hub k hk)).trans_eq ?_
      have hp : 0 < 1-r := by linarith
      field_simp
      ring
    · rw [not_nonempty_iff_eq_empty.mp hK, sum_empty]
      exact div_nonneg hm (by linarith)

private lemma root_pow (R : ℝ) (h : 0 ≤ R) (g : ℕ) :
    √(R * 2^g) = √R * (√2)^g := by
  rw [Real.sqrt_mul h, ← Real.sqrt_sq (by positivity : 0 ≤ (√2)^g),
    ← pow_mul, mul_comm g, pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Count records ending after the early window by dyadic bands. Each
band costs at most twice the early square-root scale times the geometric
series constant. -/
theorem capped_profile_bound (K : Finset ℕ) (n : ℕ → ℝ) (g : ℕ)
    {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hr' : r < 1)
    (hsep : ∀ i ∈ K, ∀ k ∈ K, i < k → √(n i) ≤ r * √(n k))
    (hub : ∀ k ∈ K, n k ≤ R * 2^g) :
    ∑ k ∈ K, √(min (n k) R) ≤ (1+(g:ℝ)) * (2/(1-r)) * √R := by
  have hp : 0 < 1-r := by linarith
  have hroot := Real.sqrt_pos.mpr hR
  induction g generalizing K with
  | zero =>
    simp only [pow_zero,mul_one] at hub
    refine (sum_le_sum (fun i _ => Real.sqrt_le_sqrt (min_le_left _ _))).trans ?_
    refine (geometric_profile_bound K (fun k => √(n k)) hr hr' hroot.le hsep
      (fun k hk => Real.sqrt_le_sqrt (hub k hk))).trans ?_
    simp only [Nat.cast_zero, add_zero, one_mul]
    field_simp
    linarith
  | succ g ih =>
    let L := K.filter (fun k => n k ≤ R * 2^g)
    let H := K.filter (fun k => ¬ n k ≤ R * 2^g)
    have hl := ih L
      (fun i hi k hk => hsep i (mem_filter.mp hi).1 k (mem_filter.mp hk).1)
      (fun k hk => (mem_filter.mp hk).2)
    have hh := geometric_profile_bound H (fun k => √(n k)) hr hr'
      (Real.sqrt_nonneg (R*2^(g+1)))
      (fun i hi k hk => hsep i (mem_filter.mp hi).1 k (mem_filter.mp hk).1)
      (fun k hk => Real.sqrt_le_sqrt (hub k (mem_filter.mp hk).1))
    have hs : (∑ k ∈ H, √(min (n k) R)) ≤ 2/(1-r) * √R := by
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (√2)^g)
      rw [sum_mul]
      refine (sum_le_sum (s := H) (g := fun k => √(n k)) ?_).trans (hh.trans ?_)
      · intro k hk
        refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (min_le_right _ _))
          (by positivity : (0:ℝ) ≤ (√2)^g)).trans ?_
        rw [← root_pow R hR.le]
        exact Real.sqrt_le_sqrt (le_of_not_ge (mem_filter.mp hk).2)
      · rw [root_pow R hR.le,pow_succ]
        have hb : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        field_simp
        exact hb
    rw [← sum_filter_add_sum_filter_not K (fun k => n k ≤ R * 2^g)]
    refine (add_le_add hl hs).trans_eq ?_
    rw [Nat.cast_succ]
    ring


/-- Derive the one-block norm estimate from bounded sensitivity on at
most M active coordinates. The support size bound need not be integral. -/
theorem slopeNorm_of_support (A : Finset ι) (f : ι → ℝ) {M C : ℝ}
    (hc : 0 ≤ C) (hf : ∀ a ∈ A, |f a| ≤ C)
    (hs : ((A.filter (fun a => f a ≠ 0)).card : ℝ) ≤ M) :
    slopeNorm A f ≤ C * √M := by
  let B := A.filter (fun a => f a ≠ 0)
  have hb : B ⊆ A := filter_subset _ _
  have hm : 0 ≤ M := le_trans (Nat.cast_nonneg _) hs
  have he : (∑ i ∈ B, f i ^ 2) = ∑ i ∈ A, f i ^ 2 := by
    apply sum_subset hb
    intro a ha hn
    have hz : f a = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨ha,h⟩)
    rw [hz]
    norm_num
  unfold slopeNorm
  rw [← he, Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hm]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i ∈ B, C^2 := sum_le_sum fun i hi =>
      sq_le_sq.mpr ((hf i (hb hi)).trans (le_abs_self _))
    _ = (B.card : ℝ) * C^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ C^2 * M := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

/-- The Euclidean norm of the full normalized score's slope vector is
bounded by a geometric lag with a linear prefactor. The two scales are
R (past cutoff) and R·2^g (late cutoff). -/
theorem normalized_score_slope (A : Finset ι) (K : Finset ℕ)
    (d : ℕ → ι → ℝ) (e : ι → ℝ) (n : ℕ → ℝ) (g : ℕ)
    {R r C c σ : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hr' : r < 1)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hsep : ∀ i ∈ K, ∀ k ∈ K, i < k → √(n i) ≤ r * √(n k))
    (hub : ∀ k ∈ K, n k ≤ R * 2^g)
    (hσ : c * √(R * 2^g) ≤ σ)
    (hd : ∀ k ∈ K, slopeNorm A (d k) ≤ C * √(min (n k) R))
    (he : slopeNorm A e ≤ C * √R) :
    slopeNorm A (fun a => scoreSlope K d e a / σ) ≤
      (C * (2/(1-r)+1)/c) * ((1+(g:ℝ)) * (1/√2)^g) := by
  have hs : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have hp : 0 < 1-r := by linarith
  have hroot := Real.sqrt_pos.mpr hR
  have hs' := sum_le_sum hd
  rw [← mul_sum] at hs'
  have H := (scoreSlope_triangle A K d e).trans
    (add_le_add (hs'.trans (mul_le_mul_of_nonneg_left
      (capped_profile_bound K n g hR hr hr' hsep hub) hC)) he)
  rw [slopeNorm_div _ _ hs, div_le_iff₀ hs]
  refine H.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hσ (by positivity)))
  rw [root_pow R hR.le,div_pow,one_pow]
  have heq :
      C * (2 / (1 - r) + 1) / c * ((1 + (g : ℝ)) * (1 / (√2)^g)) *
        (c * (√R * (√2)^g)) =
      C * (2 / (1-r)+1) * (1+(g:ℝ)) * √R := by
    field_simp
  rw [heq]
  linarith [show 0 ≤ C * (g:ℝ) * √R by positivity]

end Irregular
