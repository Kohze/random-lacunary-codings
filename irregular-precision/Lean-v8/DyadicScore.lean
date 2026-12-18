import BalancedDensity
import LateWindows

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

theorem dyadic_last {q : Resets} (hs : ∀ k, q.s k = 2^k+1) (k : ℕ) :
    lastDate q k = 2^(k+1) := by simp [lastDate,hs]

theorem dyadic_index_bound {q : Resets} (hs : ∀ k, q.s k = 2^k+1)
    (u : Eligible q) : u.val.2 ≤ u.val.1 := by
  have h := firstTest_spec q u
  have ht := h.1.1.trans_lt h.2.2.1
  rw [hs] at ht
  by_contra! hn
  have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  omega

def endpointIndex (q : Resets) (hs : ∀ k, q.s k = 2^k+1) (k : ℕ) : Eligible q := by
  refine ⟨(k+1,k),2^(k+1),mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,le_rfl,?_,?_⟩⟩
  · dsimp
    rw [hs,pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  · exact (dyadic_last hs k).ge
  · exact pow_lt_pow_right₀ (by norm_num) (by omega)
  · dsimp
    rw [hs]
    push_cast
    rw [pow_succ]
    have h := q.small
    nlinarith [show 0 < (2:ℝ)^k by positivity]

theorem endpointIndex_injective (q : Resets) (hs : ∀ k, q.s k = 2^k+1) :
    Function.Injective (endpointIndex q hs) := fun _ _ h => congrArg
      (fun u : Eligible q => u.val.2) h

theorem dyadic_buffer {q : Resets} (hs : ∀ k, q.s k = 2^k+1)
    {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ u : Eligible q in cofinite, C * ((u.val.2:ℝ)+1)^2 ≤ 2 * resetBuffer q u := by
  have hp := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 9/20)
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 hp).const_mul (4*C)
  rw [mul_zero] at h
  have ht := eligible_epoch_tendsto q
  filter_upwards [ht.eventually (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 2))),
    ht.eventually (eventually_ge_atTop 1)] with u hu h₁
  have h₂ : (u.val.2:ℝ) + 1 ≤ 2*(u.val.1:ℝ) := by
    have hk := dyadic_index_bound hs u
    have he : u.val.2+1 ≤ 2*u.val.1 := by omega
    exact_mod_cast he
  change 4*C * ((u.val.1:ℝ)^2 / ((2:ℝ)^(9/20:ℝ))^u.val.1) < 2 at hu
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), ← Real.rpow_mul_natCast (by norm_num)] at hu
  unfold resetBuffer
  rw [mul_comm (u.val.1:ℝ)]
  calc
    _ ≤ C * (2*(u.val.1:ℝ))^2 := by gcongr
    _ = 4*C * (u.val.1:ℝ)^2 := by ring
    _ ≤ _ := hu.le

end Irregular
