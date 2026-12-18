import SpikeCost
import SpikeBarrier

open Real Finset Filter
noncomputable section
namespace Irregular

def lateBand (K : ℝ) (n : ℕ) := (Icc 1 n).filter fun t : ℕ => (n:ℝ) ≤ K*t

structure SpikeGeometry (s n p : ℕ) (r : ℝ) : Prop where
  rate : 2 ≤ r
  large : 10000*r^3 ≤ √(n:ℝ)
  lower : 8*r*√(n:ℝ) ≤ (s:ℝ)
  upper : (s:ℝ) ≤ 16*r*√(n:ℝ)
  left : (n:ℝ) ≤ 3*p
  right : 2*p ≤ n

variable {s n p : ℕ} {r z τ : ℝ}

theorem spike_sizes (g : SpikeGeometry s n p r) :
    0 < p ∧ 100*r ≤ √(p:ℝ) ∧
    100*(s:ℝ) ≤ n ∧ 8*r^2*s ≤ (p:ℝ)-s := by
  have h := g.rate
  have hr : r ≤ r^3 := by simpa using (pow_le_pow_right₀
    (by linarith : 1 ≤ r) (by decide : 1 ≤ 3))
  have h₁ : 10000*r ≤ √(n:ℝ) := by linarith [g.large]
  have h₂ : 10000*r ≤ 2*√(p:ℝ) := by
    apply h₁.trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith [g.left, Nat.cast_nonneg (α := ℝ) p]
  have h₃ : 100*(s:ℝ) ≤ n := by
    linarith only [g.upper,Real.sq_sqrt (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (n:ℝ)),
      mul_nonneg (by linarith : 0 ≤ r) (sqrt_nonneg (n:ℝ))]
  have h₄ : 8*r^2*s ≤ (p:ℝ)-s := by
    have hb := mul_le_mul_of_nonneg_right g.large (sqrt_nonneg (n:ℝ))
    have hc := mul_le_mul_of_nonneg_left g.upper (sq_nonneg r)
    linarith only [h₃,hb,hc,g.left,Real.sq_sqrt (Nat.cast_nonneg n),Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by exact_mod_cast (Real.sqrt_pos.mp (by linarith : 0 < √(p:ℝ))), by linarith,h₃,h₄⟩

theorem spike_width_bounds (g : SpikeGeometry s n p r) (hτ : 0 < τ)
    (hz : 2 ≤ z) (hu : z ≤ 2*r) :
    let w := spikeWidth (4*τ) τ τ s p z
    0 ≤ w ∧ 2*w ≤ (s:ℝ) ∧ s ≤ p ∧ p ≤ n ∧
    2*w ≤ (p:ℝ)-s ∧ 2*w ≤ (n:ℝ)-p := by
  obtain ⟨hp,_,h₁,_⟩ := spike_sizes g
  have h₂ : 2*(p:ℝ) ≤ n := by exact_mod_cast g.right
  have hp' : p ≤ n := by have := g.right; omega
  have h₃ : z*√(p:ℝ) ≤ 2*r*√(n:ℝ) := by
    have hz' : 0 ≤ z := by linarith
    gcongr
    linarith
  have hw : spikeWidth (4*τ) τ τ s p z = ((s:ℝ)-z*√(p:ℝ))/4 := by
    unfold spikeWidth
    field_simp
  have hz' : 0 ≤ z := by linarith
  have ha := mul_nonneg hz' (sqrt_nonneg (p:ℝ))
  have hb := g.left
  have hc := g.lower
  have hd := Nat.cast_nonneg (α := ℝ) s
  dsimp only
  rw [hw]
  exact ⟨by linarith,by linarith, Nat.cast_le (α := ℝ) |>.mp (by linarith),
    hp',by linarith,by linarith⟩

theorem spike_log_band (g : SpikeGeometry s n p r) (hz : 2 ≤ z) (hu : z ≤ 2*r) :
    ∃ b l : ℝ, 0 ≤ l ∧ z^2*l ≤ 1 ∧ ∀ t : ℕ,
      |(t:ℝ)-p| ≤ s → b ≤ log (t:ℝ) ∧ log (t:ℝ) ≤ b+l := by
  obtain ⟨hp,_,h₁,h₂⟩ := spike_sizes g
  have hp' : 0 < (p:ℝ) := by positivity
  have hl : 0 < (p:ℝ)-s := by linarith [g.left]
  refine ⟨log ((p:ℝ)-s),2*s/((p:ℝ)-s),by positivity,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hl,one_mul]
    have hsq : z^2 ≤ (2*r)^2 := by gcongr
    linarith only [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) s),h₂]
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  have ht' : (p:ℝ)-s ≤ t := by linarith
  refine ⟨Real.log_le_log hl ht',?_⟩
  rw [add_comm,← sub_le_iff_le_add,← Real.log_div (hl.trans_le ht').ne' hl.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos (hl.trans_le ht') hl)).trans
  rw [div_sub_one hl.ne']
  exact div_le_div_of_nonneg_right (by linarith) hl.le

theorem spike_rounding (g : SpikeGeometry s n p r) (hτ : 0 < τ)
    (hz : 2 ≤ z) (hu : z ≤ 2*r) :
    z + 4*τ/(τ*√(p:ℝ)) ≤ √(z^2+1) := by
  obtain ⟨hp,hh,_⟩ := spike_sizes g
  have h : 0 < √(p:ℝ) := by positivity
  rw [mul_comm 4 τ, mul_div_mul_left _ _ hτ.ne']
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : 8*z+4 ≤ √(p:ℝ)) h.le]

end Irregular
