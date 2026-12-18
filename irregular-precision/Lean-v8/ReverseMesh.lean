import Mathlib.Analysis.PSeries

open Finset Real
noncomputable section
namespace Irregular

/-- Distinct grid centers in a radius R enlarged by one mesh on each
    side. The additive three also covers a radius smaller than the mesh. -/
theorem mesh_card_span (S : Finset ℤ) {x R m : ℝ} (hR : 0 ≤ R) (hm : 0 < m)
    (h : ∀ k ∈ S, |(k:ℝ)*m - x| ≤ R+m) :
    (S.card:ℝ) ≤ 2*R/m + 3 := by
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    have hab : a ≤ b := S.min'_le_max' hS
    have hs : S ⊆ Icc a b :=
      fun k hk => mem_Icc.mpr ⟨S.min'_le _ hk, S.le_max' _ hk⟩
    have hc : ((Icc a b).card:ℝ) = (b:ℝ)+1-a := by
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      rfl
    have ha := (abs_le.mp (h a (S.min'_mem hS))).1
    have hb := (abs_le.mp (h b (S.max'_mem hS))).2
    refine (Nat.cast_le.mpr (card_le_card hs)).trans (hc.le.trans ?_)
    rw [← sub_le_iff_le_add, le_div_iff₀ hm]
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero]
    positivity

/-- Reverse counting for one retained block. Only the earlier mesh
    enters as a denominator; the physical radius already contains any
    error inherited from the later center. -/
theorem reverse_mesh_card (S : Finset ℤ) {P T b p G C x : ℝ}
    (hP : 0 ≤ P) (hT : 1 ≤ T) (hb : 1 ≤ b) (hb' : b ≤ 2*T) (hC : 0 ≤ C)
    (h : ∀ k ∈ S, |(k:ℝ)*(b^(-P)*exp (-p)) - x| ≤ C*T*exp (-G) + b^(-P)*exp (-p)) :
    (S.card:ℝ) ≤ (2*C+4)*(2*T)^(P+1)*exp (max (p-G) 0) := by
  have hT0 := zero_lt_one.trans_le hT
  have hb0 := zero_lt_one.trans_le hb
  have hT1 : 1 ≤ 2*T := by linarith
  have hp : 0 < b^P := by positivity
  have hratio : 2*(C*T*exp (-G))/(b^(-P)*exp (-p)) = 2*C*(b^P*T)*exp (p-G) := by
    rw [Real.rpow_neg hb0.le, exp_neg, exp_neg, exp_sub]
    field_simp
  have hpow : b^P*T ≤ (2*T)^(P+1) := by
    rw [Real.rpow_add_one (by positivity)]
    exact mul_le_mul (Real.rpow_le_rpow hb0.le hb' hP) (by linarith) hT0.le (by positivity)
  have hunit : 1 ≤ (2*T)^(P+1)*exp (max (p-G) 0) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hT1 (by positivity))
      (Real.one_le_exp_iff.mpr (le_max_right _ _))
  apply (mesh_card_span S (by positivity) (by positivity) h).trans
  rw [hratio]
  have hterm : 2*C*(b^P*T)*exp (p-G) ≤ 2*C*(2*T)^(P+1)*exp (max (p-G) 0) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
      (Real.exp_le_exp.mpr (le_max_left _ _)) (exp_pos _).le (by positivity)
  linarith only [hterm,hunit]

/-- At the terminal center no report precision is used. -/
theorem terminal_mesh_card (S : Finset ℤ) {P T b p C x : ℝ}
    (hP : 0 ≤ P) (hT : 1 ≤ T) (hb : 1 ≤ b) (hb' : b ≤ 2*T) (hC : 0 ≤ C)
    (hp : 0 ≤ p)
    (h : ∀ k ∈ S, |(k:ℝ)*(b^(-P)*exp (-p)) - x| ≤ C*T + b^(-P)*exp (-p)) :
    (S.card:ℝ) ≤ (2*C+4)*(2*T)^(P+1)*exp p := by
  simpa only [sub_zero,max_eq_left hp] using reverse_mesh_card S hP hT hb hb' hC
    (G := 0) (p := p) (x := x) (by simpa only [neg_zero,exp_zero,mul_one] using h)

end Irregular
