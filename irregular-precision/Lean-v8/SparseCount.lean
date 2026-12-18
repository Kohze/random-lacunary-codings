import ThinMass
import MaskedPiece
open Filter Real Finset
open scoped Classical
noncomputable section
namespace Irregular

def sparseRate (q : Resets) := 2/log 2 + 2/log (1+q.δ/2)

theorem sparse_rate_pos (q : Resets) : 0 < sparseRate q := by
  have h := Real.log_pos (show 1 < 1+q.δ/2 by linarith [q.pos])
  have h₂ := Real.log_pos (show (1:ℝ)<2 by norm_num)
  unfold sparseRate
  positivity

theorem sparse_log_bound (q : Resets) (k : ℕ) :
    ((k:ℝ)-1)*log (1+q.δ/2) ≤ 2*log ((sparseResets q).s k:ℝ) := by
  have hp := Real.log_pos (show 1 < 1+q.δ/2 by linarith [q.pos])
  have hz (i : ℕ) : 0 ≤ log ((sparseResets q).s i:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (block_bounds (sparseResets q) i).1)
  induction k using Nat.twoStepInduction with
  | zero => norm_num; linarith [hz 0]
  | one => norm_num; linarith [hz 1]
  | more k ih _ =>
    have ha : 0 < 1+q.δ/2 := by linarith [q.pos]
    have hb : 0 < ((sparseResets q).s k:ℝ) := Nat.cast_pos.mpr (block_bounds _ _).1
    have hg := Real.log_le_log (mul_pos ha hb) (two_step_growth q k)
    rw [Real.log_mul ha.ne' hb.ne'] at hg
    push_cast
    linarith

def hiddenDates (q : Resets) := Set.range (sparseResets q).s

theorem sparse_date_count (q : Resets) (t : ℕ) :
    (observationCount (hiddenDates q) t:ℝ) ≤ sparseRate q * log (2+(t:ℝ)) := by
  let D := (Icc 1 t).filter fun j => j ∈ hiddenDates q
  have hr := sparse_rate_pos q
  have hl : log 2 ≤ log (2+(t:ℝ)) := Real.log_le_log (by norm_num) (by simp)
  have hl₂ := Real.log_pos (show (1:ℝ)<2 by norm_num)
  by_cases h : D.Nonempty
  · obtain ⟨ht,k,hk⟩ := mem_filter.mp (D.max'_mem h)
    have hsub : D ⊆ (range (k+1)).image (sparseResets q).s := by
      intro j hj
      obtain ⟨i,rfl⟩ := (mem_filter.mp hj).2
      have he := le_max' D _ hj
      rw [← hk] at he
      exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le
        ((sparseResets q).mono.le_iff_le.mp he)),rfl⟩
    have hc : D.card ≤ k+1 :=
      (card_le_card hsub).trans (card_image_le.trans (card_range (k+1)).le)
    have hb : ((sparseResets q).s k:ℝ) ≤ t := by exact_mod_cast hk.le.trans (mem_Icc.mp ht).2
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (block_bounds (sparseResets q) k).1)
      (show ((sparseResets q).s k:ℝ) ≤ 2+(t:ℝ) by linarith)
    have hp := Real.log_pos (show 1 < 1+q.δ/2 by linarith [q.pos])
    have ha : (k:ℝ)-1 ≤ 2/log (1+q.δ/2)*log (2+(t:ℝ)) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hp]
      linarith [sparse_log_bound q k]
    have hh : 2 ≤ 2/log 2*log (2+(t:ℝ)) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hl₂]
      linarith
    change (D.card:ℝ) ≤ _
    apply (Nat.cast_le.mpr hc).trans
    rw [sparseRate,add_mul,Nat.cast_add_one]
    linarith
  change (D.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  exact mul_nonneg hr.le (hl₂.le.trans hl)

end Irregular
