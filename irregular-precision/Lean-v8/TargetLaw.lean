import BlockTargets
import WalkSmall

open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped Topology
noncomputable section
namespace Irregular

def terminalScore (m : ℕ → ℕ) (I τ : ℝ) (k : ℕ) (ω : ℕ → ℝ) :=
  I * m k - I/4*(2:ℝ)^(k+1) - τ*streamWalk 1 ω (2^(k+1))

def terminalLevel (m : ℕ → ℕ) (I τ : ℝ) (k : ℕ) :=
  (I/4*(2:ℝ)^(k+1) - I*m k) / (τ * √((2:ℝ)^(k+1)))

theorem terminal_law (m : ℕ → ℕ) (I : ℝ) {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    canonicalWalk.real {x | 0 < terminalScore m I τ k x} =
      normalTail (terminalLevel m I τ k) := by
  let t := (2:ℕ)^(k+1)
  have ht : 0 < t := by unfold t; positivity
  have hh := gaussianReal_div_const (gaussianReal_neg (canonical_walk_law 1 t)) (√(t:ℝ))
  have hv : NNReal.mk ((√(t:ℝ))^2) (sq_nonneg _) = (t : NNReal) := by
    ext
    simp [Real.sq_sqrt]
  have hn : (t:NNReal) ≠ 0 := by positivity
  rw [hv, div_self hn] at hh
  have h : HasLaw (fun x => -streamWalk 1 x t / √(t:ℝ)) (gaussianReal 0 1) canonicalWalk := by
    simpa using hh
  let U := Set.Ioi (terminalLevel m I τ k)
  have he : {x | 0 < terminalScore m I τ k x} =
      (fun x => -streamWalk 1 x t / √(t:ℝ)) ⁻¹' U := by
    ext x
    change 0 < terminalScore m I τ k x ↔ terminalLevel m I τ k < -streamWalk 1 x t / √(t:ℝ)
    unfold terminalLevel terminalScore
    have ht' : (t:ℝ) = (2:ℝ)^(k+1) := by simp [t]
    rw [← ht',← div_div] 
    have hp : 0 < √(t:ℝ) := by positivity
    rw [div_lt_div_iff_of_pos_right hp, div_lt_iff₀ hτ]
    unfold t
    constructor <;> intro <;> linarith
  rw [he]
  unfold normalTail Measure.real
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable (show MeasurableSet U from measurableSet_Ioi),
    h.map_eq]

theorem target_nonnegative {I τ : ℝ} {z : ℕ → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hb : ∀ i, z i ≤ 2*√(log (i:ℝ))) :
    ∀ᶠ k : ℕ in atTop, 0 ≤ targetReal I τ z k := by
  filter_upwards [(target_density I τ hz hb).eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with k h
  have hp : 0 < (targetCount I τ z k : ℝ) := by
    by_contra! hn
    exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hn (by positivity : (0:ℝ) ≤ 2^k))) h
  have hk : 0 < targetCount I τ z k := by exact_mod_cast hp
  exact zero_le_one.trans (Nat.floor_pos.mp hk)

theorem target_level_bound {I τ : ℝ} (hI : 0 < I) (hτ : 0 < τ) {z : ℕ → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hb : ∀ i, z i ≤ 2*√(log (i:ℝ))) :
    ∀ᶠ k in atTop, |terminalLevel (targetCount I τ z) I τ k - z (k+1)| ≤
      (I/τ) / √(log (k:ℝ)) := by
  filter_upwards [target_nonnegative (I := I) (τ := τ) hz hb, eventually_gt_atTop 1] with k h hk
  have h₁ : (1:ℝ) < k := by exact_mod_cast hk
  have hlog := Real.log_pos h₁
  have h₂ : log (k:ℝ) ≤ (2:ℝ)^(k+1) := by
    have h' : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    rw [pow_succ]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < k by linarith)]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ I/τ)
    (Real.sqrt_pos.mpr hlog) (Real.sqrt_le_sqrt h₂))
  have h3 := Nat.floor_le h
  have h4 := Nat.lt_floor_add_one (targetReal I τ z k)
  have he : terminalLevel (targetCount I τ z) I τ k - z (k+1) =
      I * (targetReal I τ z k - (targetCount I τ z k:ℝ)) / (τ * √((2:ℝ)^(k+1))) := by
    unfold terminalLevel targetReal
    rw [pow_succ]
    field_simp
    ring
  rw [he, abs_div, abs_of_pos (by positivity : 0 < τ * √((2:ℝ)^(k+1))),
    div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [abs_mul,abs_of_pos hI,targetCount,abs_of_nonneg (sub_nonneg.mpr h3)]
  exact mul_le_of_le_one_right hI.le (by linarith)


theorem target_tail_iff {I τ : ℝ} (hI : 0 < I) (hτ : 0 < τ) {z : ℕ → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hb : ∀ i, z i ≤ 2*√(log (i:ℝ))) :
    (Summable fun k => canonicalWalk.real {x |
      0 < terminalScore (targetCount I τ z) I τ k x}) ↔ Summable fun i => normalTail (z i) := by
  simp_rw [terminal_law _ _ hτ]
  exact (summable_normalTail_iff (z := terminalLevel (targetCount I τ z) I τ)
    (w := fun k => z (k+1)) (by positivity : 0 ≤ I/τ)
    (target_level_bound hI hτ hz hb)).trans (summable_nat_add_iff 1 (f := fun i => normalTail (z i)))

end Irregular
