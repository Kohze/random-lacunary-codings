import ResetBlocks

open Filter Real
open scoped Topology
noncomputable section
namespace Irregular

private def guardedStep (i t : ℕ) := max (t+1) ⌊(t:ℝ)^2 / (64*log (i:ℝ))⌋₊

private def guardedDates : ℕ → ℕ
  | 0 => 1
  | i+1 => guardedStep i (guardedDates i)

/-- Concrete reset parameters. The extra successor term makes the finite
    prefix strictly increasing even at i=0,1. Since s i ≥ i and log i=o(i),
    the quadratic term eventually determines every reset. -/
theorem fixed_rough_exists :
    ∃ q : Resets, q.s 0 = 1 ∧ q.δ = 1/1024 ∧
      (∀ j, q.g j = (log 2/4)*j) ∧
      (∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊) := by
  let s := guardedDates
  have hstep (i : ℕ) :
      s (i+1) = max (s i + 1) ⌊(s i:ℝ)^2 / (64*log (i:ℝ))⌋₊ := rfl
  have hm : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [hstep]
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  let q : Resets := { s := s
                      g := fun j => (log 2 / 4) * j
                      δ := 1/1024
                      pos := by norm_num
                      small := by norm_num
                      first := by change (0:ℕ) < 1; decide
                      mono := hm }
  refine ⟨q,rfl,rfl,fun _ => rfl,?_⟩
  have ht : Tendsto (fun i : ℕ => log (i:ℝ) / (i:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero,pow_one] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 1,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/128))] with i hi hl
  have hi' : 1 < (i:ℝ) := by exact_mod_cast hi
  have hs : (i:ℝ) ≤ s i := by exact_mod_cast hm.id_le i
  have hp := log_pos hi'
  have hh := (div_lt_iff₀ (zero_lt_one.trans hi')).mp hl
  change s (i+1) = ⌊(s i:ℝ)^2 / (64*log (i:ℝ))⌋₊
  rw [hstep]
  apply max_eq_right
  apply Nat.le_floor
  rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2*(s i:ℝ)) * ((s i:ℝ)/2) := by gcongr <;> linarith
    _ = _ := by ring

end Irregular
