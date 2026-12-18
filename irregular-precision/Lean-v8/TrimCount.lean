import PieceWalk

open Real
open scoped Classical
noncomputable section
namespace Irregular

/-- Last date omitted from the start of the segment. -/
def trimStart (s b : ℕ) := s-1+⌈(b:ℝ)^(3/20:ℝ)⌉₊

def keepSegment (O : Set ℕ) (m s b t : ℕ) : Prop :=
  m ≤ s ∧ (b:ℝ)^(3/10:ℝ) ≤
    ((observationCount O t - observationCount O (trimStart s b) : ℕ) : ℝ)

def trimmed (O : Set ℕ) (F : ℕ → ℝ) (m s b t : ℕ) :=
  if keepSegment O m s b t then F t-F (trimStart s b) else 0

theorem keepSegment_lt {O : Set ℕ} {m s b t : ℕ} (h : keepSegment O m s b t)
    (hb : 0 < b) : trimStart s b < t := by
  by_contra! ht
  have hu := h.2
  rw [Nat.sub_eq_zero_of_le (observationCount_mono O ht), Nat.cast_zero] at hu
  exact (not_lt_of_ge hu) (by positivity)

private theorem trim_prefix_count (O : Set ℕ) (s b : ℕ) (hb : 0 < b) :
    (observationCount O (trimStart s b):ℝ) - observationCount O (s-1) ≤
      2*(b:ℝ)^(3/10:ℝ) := by
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have h₁ : 1 ≤ (b:ℝ)^(3/10:ℝ) := Real.one_le_rpow hb' (by norm_num)
  have h₂ : (b:ℝ)^(3/20:ℝ) ≤ (b:ℝ)^(3/10:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb' (by norm_num)
  obtain ⟨hmono,hgap⟩ := observationCount_gap O (s-1) (trimStart s b) (Nat.le_add_right _ _)
  have h : (observationCount O (trimStart s b):ℝ) - observationCount O (s-1) ≤
      (⌈(b:ℝ)^(3/20:ℝ)⌉₊ : ℝ) := by
    rw [← Nat.cast_sub hmono]
    unfold trimStart at hgap
    rw [Nat.add_sub_cancel_left] at hgap
    exact_mod_cast hgap
  linarith only [h,h₁,h₂,Nat.ceil_lt_add_one (show 0 ≤ (b:ℝ)^(3/20:ℝ) by positivity)]

/-- The loss is controlled by the price of the omitted prefix and the
    observation threshold. Discarded initial blocks have a fixed end bound
    A, required because the scale b may otherwise be arbitrarily large. -/
theorem trim_loss (O : Set ℕ) (F : ℕ → ℝ) (m A : ℕ) {L : ℝ} (hl : 0 ≤ L)
    (hf : ∀ i t : ℕ, i ≤ t →
      F t-F i ≤ L*((observationCount O t:ℝ)-observationCount O i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s b t : ℕ, 0 < s → s ≤ t → t ≤ 2*b → (s < m → t ≤ A) →
      F t-F (s-1) ≤ trimmed O F m s b t + C*(b:ℝ)^(3/10:ℝ) := by
  refine ⟨L*((A:ℝ)+3), by positivity, ?_⟩
  intro s b t hs hst htb hA
  have hb : 0 < b := by omega
  let R := (b:ℝ)^(3/10:ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hb) (by norm_num)
  have hpos := zero_le_one.trans hR
  have haux : 3*R ≤ ((A:ℝ)+3)*R := by
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hpos
  have hp := trim_prefix_count O s b hb
  rw [trimmed, mul_assoc]
  split
  · have hle : s-1 ≤ trimStart s b := Nat.le_add_right _ _
    have hd := (hf _ _ hle).trans (mul_le_mul_of_nonneg_left
      (hp.trans (show 2*R ≤ ((A:ℝ)+3)*R by linarith)) hl)
    linarith only [hd]
  · rename_i hk
    rw [zero_add]
    refine (hf _ _ ((Nat.sub_le s 1).trans hst)).trans (mul_le_mul_of_nonneg_left ?_ hl)
    by_cases hms : m ≤ s
    · have hcnt : (observationCount O t:ℝ) - observationCount O (trimStart s b) ≤ R := by
        rcases le_total (observationCount O (trimStart s b)) (observationCount O t) with h|h
        · rw [← Nat.cast_sub h]
          exact le_of_not_ge fun hu => hk ⟨hms,hu⟩
        · exact (sub_nonpos.mpr (Nat.cast_le.mpr h)).trans hpos
      exact le_trans (by linarith only [hp,hcnt] :
        (observationCount O t:ℝ) - observationCount O (s-1) ≤ 3*R) haux
    · have hu : (observationCount O t:ℝ) ≤ A := by
        exact_mod_cast (observationCount_le O t).trans (hA (lt_of_not_ge hms))
      exact ((sub_le_self _ (by positivity)).trans hu).trans
        ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
          (le_mul_of_one_le_right (by positivity) hR))

end Irregular
