import CycleError
open Real Finset
noncomputable section
namespace Lacunary

/-- p is surviving mass, m is its unnormalized potential, a is the
reciprocal-height comparison and h the time increment. For sign +1 we
use a lower estimate of reciprocal height. For sign -1 we use an upper
estimate. No crossing probabilities are assumed small. -/
theorem stopped_step {p p' m m' a a' h s drift out ε B : ℝ}
    (hs : |s| = 1) (ha : 0 ≤ a) (hh : 0 ≤ h) (hm : |m| ≤ B) (hm' : |m'| ≤ B)
    (hd : |drift - h*p| ≤ ε) (hid : m' = m + drift - out)
    (hc : s*(a*out - (p-p')) ≤ 0) :
    s*(p' - a'*m') ≤ (1-a*h)*(s*(p-a*m)) +
      (a*ε + (|a'-a| + a^2*h)*B) := by
  have h₁ : -(s*a*(drift-h*p)) ≤ a*ε := by
    refine le_trans (neg_le_abs _) ?_
    rw [abs_mul,abs_mul,hs,abs_of_nonneg ha,one_mul]
    exact mul_le_mul_of_nonneg_left hd ha
  have h₂ : -(s*(a'-a)*m') ≤ |a'-a| *B := by
    refine le_trans (neg_le_abs _) ?_
    rw [abs_mul,abs_mul,hs,one_mul]
    exact mul_le_mul_of_nonneg_left hm' (abs_nonneg _)
  have h₃ : -(s*(a^2*h)*m) ≤ a^2*h*B := by
    refine le_trans (neg_le_abs _) ?_
    rw [abs_mul,abs_mul,hs,one_mul,abs_of_nonneg (by positivity : 0 ≤ a^2*h)]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  linarith only [h₁,h₂,h₃,hc,congrArg (fun x => s*a*x) hid]

/-- One-sided propagation with a deterministic accumulated loss. -/
theorem stopped_propagate (y r e : ℕ → ℝ) {l n : ℕ} (hln : l ≤ n) {b E : ℝ}
    (h₀ : y l ≤ b + E) (hE : 0 ≤ E)
    (hr : ∀ j ∈ Ico l n, 0 ≤ r j ∧ r j ≤ 1)
    (he : ∀ j ∈ Ico l n, 0 ≤ e j)
    (hstep : ∀ j ∈ Ico l n, y (j+1) ≤ (1-r j)*y j + e j) :
    y n ≤ b*(∏ j ∈ Ico l n, (1-r j)) + (E + ∑ j ∈ Ico l n, e j) := by
  induction n, hln using Nat.le_induction with
  | base => simpa using h₀
  | succ k hk ih =>
    have sub (j : ℕ) (hj : j ∈ Ico l k) : j ∈ Ico l (k+1) := by
      simp only [mem_Ico] at *
      omega
    have h := ih (fun j hj => hr j (sub j hj)) (fun j hj => he j (sub j hj))
      (fun j hj => hstep j (sub j hj))
    have hmem : k ∈ Ico l (k+1) := mem_Ico.mpr ⟨hk,Nat.lt_succ_self _⟩
    have hp := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hr k hmem).2)
    have hpos := mul_nonneg (hr k hmem).1
      (add_nonneg hE (sum_nonneg (s := Ico l k) fun j hj => he j (sub j hj)))
    rw [prod_Ico_succ_top hk,sum_Ico_succ_top hk]
    linarith only [hp,hstep k hmem,hpos]

/-- The same deterministic estimate with an arbitrary envelope for
the start, end and total local error. -/
theorem stopped_product (p m a h ε out : ℕ → ℝ) {l n : ℕ} (hln : l ≤ n)
    {s B E : ℝ} (hs : |s| = 1) (hB : 0 ≤ B)
    (h₀ : s*(p l - 1) ≤ E) (hE : 0 ≤ E)
    (hm : ∀ j ∈ Icc l n, |m j| ≤ B)
    (ha : ∀ j ∈ Icc l n, 0 ≤ a j)
    (hh : ∀ j ∈ Ico l n, 0 ≤ h j ∧ a j*h j ≤ 1)
    (hd : ∀ j ∈ Ico l n, |(m (j+1) + out j) - m j - h j*p j| ≤ ε j)
    (hc : ∀ j ∈ Ico l n, s*(a j*out j - (p j - p (j+1))) ≤ 0) :
    s*(p n - ∏ j ∈ Ico l n, (1-a j*h j)) ≤
      E + (a l + a n)*B +
      ∑ j ∈ Ico l n, (a j*ε j + (|a (j+1)-a j| + (a j)^2*h j)*B) := by
  have terminal (j : ℕ) (hj : j ∈ Icc l n) : |s*a j*m j| ≤ a j*B := by
    rw [abs_mul,abs_mul,hs,abs_of_nonneg (ha j hj),one_mul]
    exact mul_le_mul_of_nonneg_left (hm j hj) (ha j hj)
  have hi : l ∈ Icc l n := mem_Icc.mpr ⟨le_rfl,hln⟩
  have ht : n ∈ Icc l n := mem_Icc.mpr ⟨hln,le_rfl⟩
  have sub (j : ℕ) (hj : j ∈ Ico l n) : j ∈ Icc l n ∧ j+1 ∈ Icc l n := by
    simp only [mem_Icc,mem_Ico] at *
    omega
  have hb := stopped_propagate (fun j => s*(p j-a j*m j)) (fun j => a j*h j)
    (fun j => a j*ε j+(|a (j+1)-a j|+(a j)^2*h j)*B) hln (b := s) (E := E+a l*B)
    (by linarith only [h₀,(abs_le.mp (terminal l hi)).1])
    (add_nonneg hE (mul_nonneg (ha l hi) hB))
    (fun j hj => ⟨mul_nonneg (ha j (sub j hj).1) (hh j hj).1,(hh j hj).2⟩)
    (fun j hj => by
      have := (abs_nonneg _).trans (hd j hj)
      have := ha j (sub j hj).1
      have := (hh j hj).1
      positivity)
    (fun j hj => stopped_step hs (ha j (sub j hj).1) (hh j hj).1
      (hm j (sub j hj).1) (hm (j+1) (sub j hj).2) (hd j hj) (by ring) (hc j hj))
  linarith only [hb,(abs_le.mp (terminal n ht)).2]

end Lacunary
