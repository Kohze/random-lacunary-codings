import StoppedProduct

open Real Finset
noncomputable section
namespace Lacunary

def tick (j : ℕ) : ℝ := 1 / ((j:ℝ) + 1)

/-- Scalar error terms for a discrete interval. H bounds its harmonic
length. A and D bound the intensity and its variation per unit log time.
δ bounds the error in the drift per unit log time. -/
def discreteLoss (E A B D δ H : ℝ) :=
  E + 4*A*B + (2*A*δ + (2*D+4*A^2)*B)*H

theorem sum_loss {l n : ℕ} {E A B D δ H k : ℝ} {a ε : ℕ → ℝ}
    (hln : l ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hk : 0 ≤ k) (hk' : k ≤ 2)
    (ha : ∀ j ∈ Icc l n, 0 ≤ a j ∧ a j ≤ A)
    (hd : ∀ j ∈ Ico l n, |a (j+1)-a j| ≤ D*tick j)
    (he : ∀ j ∈ Ico l n, ε j ≤ δ*tick j)
    (ht : ∑ j ∈ Ico l n, tick j ≤ H) :
    E + (k*a l + k*a n)*B +
      ∑ j ∈ Ico l n, (k*a j*ε j + (|k*a (j+1)-k*a j| + (k*a j)^2*tick j)*B) ≤
      discreteLoss E A B D δ H := by
  have u (j : ℕ) (hj : j ∈ Icc l n) : 0 ≤ k*a j ∧ k*a j ≤ 2*A :=
    ⟨mul_nonneg hk (ha j hj).1,mul_le_mul hk' (ha j hj).2 (ha j hj).1 (by norm_num)⟩
  unfold discreteLoss
  apply add_le_add
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hB)
    linarith [(u l (mem_Icc.mpr ⟨le_rfl,hln⟩)).2,(u n (mem_Icc.mpr ⟨hln,le_rfl⟩)).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  have htj : 0 ≤ tick j := by unfold tick; positivity
  have hu := u j (Ico_subset_Icc_self hj)
  have h₁ := (mul_le_mul_of_nonneg_left (he j hj) hu.1).trans
    (mul_le_mul_of_nonneg_right hu.2 (by positivity))
  have h₂ : |k*a (j+1)-k*a j| ≤ 2*(D*tick j) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hk]
    exact mul_le_mul hk' (hd j hj) (abs_nonneg _) (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1 hu.2 2) htj
  linarith only [h₁,mul_le_mul_of_nonneg_right (add_le_add h₂ h₃) hB]

/-- Finite product with a relative tilt and additive quadrature error. -/
theorem tilted_product {l n : ℕ} {k Q q r A : ℝ} {a : ℕ → ℝ}
    (hk : 0 ≤ k) (hk' : k ≤ 2) (ht : |k-1| ≤ r)
    (ha : ∀ j ∈ Ico l n, 0 ≤ a j*tick j ∧ a j*tick j ≤ A)
    (hA : 0 ≤ A) (hsmall : 2*A ≤ 1/2)
    (hQ : 0 ≤ Q) (hq : |(∑ j ∈ Ico l n, a j*tick j) - Q| ≤ q) :
    exp (-Q - (2*q + r*Q) - 8*A*(Q+q)) ≤ ∏ j ∈ Ico l n, (1-k*a j*tick j) ∧
    (∏ j ∈ Ico l n, (1-k*a j*tick j)) ≤ exp (-Q + (2*q+r*Q)) := by
  let p (j : ℕ) := k*a j*tick j
  have hp (j : ℕ) (hj : j ∈ Ico l n) : 0 ≤ p j ∧ p j ≤ 2*A := by
    unfold p
    rw [mul_assoc]
    exact ⟨mul_nonneg hk (ha j hj).1,mul_le_mul hk' (ha j hj).2 (ha j hj).1 (by norm_num)⟩
  have hid : ∑ j ∈ Ico l n, p j = k * ∑ j ∈ Ico l n, a j*tick j := by
    simp only [p,mul_assoc,Finset.mul_sum]
  have he : |(∑ j ∈ Ico l n, p j) - Q| ≤ 2*q + r*Q := by
    rw [hid,show k * (∑ j ∈ Ico l n, a j*tick j) - Q =
      k*((∑ j ∈ Ico l n, a j*tick j)-Q)+(k-1)*Q by ring]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg hk]
      exact mul_le_mul hk' hq (abs_nonneg _) (by norm_num)
    rw [abs_mul,abs_of_nonneg hQ]
    exact mul_le_mul_of_nonneg_right ht hQ
  have hb := cycle_product_bounds (Ico l n) p Q _ (fun i hi =>
    ⟨(hp i hi).1,(hp i hi).2.trans hsmall⟩) he
  have hs : (∑ j ∈ Ico l n, p j ^ 2) ≤ 2*A*(2*(Q+q)) := by
    have hv : (∑ j ∈ Ico l n, p j) ≤ 2*(Q+q) := by
      rw [hid]
      exact mul_le_mul hk' (by linarith only [(abs_le.mp hq).2])
        (sum_nonneg fun i hi => (ha i hi).1) (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity))
    rw [Finset.mul_sum]
    exact sum_le_sum fun j hj => by rw [sq]; exact mul_le_mul_of_nonneg_right (hp j hj).2 (hp j hj).1
  exact ⟨(exp_le_exp.mpr (by linarith only [hs])).trans hb.1,hb.2⟩

end Lacunary
