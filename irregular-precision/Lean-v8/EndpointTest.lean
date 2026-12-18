import DyadicScore
import TargetLaw

open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular

def dyadicValue (q : Resets) (m : ℕ → ℕ) (I τ : ℝ) (u : Eligible q) (x : ℕ → ℝ) :=
  walkTrace (exactCalendar q u) (observationCount (balancedMask m))
    I (√0) τ (fun t => I/4*t) x

theorem dyadic_prefix (m : ℕ → ℕ) (I τ : ℝ) (x : ℕ → ℝ) (k t : ℕ) :
    let N := observationCount (balancedMask m)
    let F := observed N I (√0) (streamWalk 0 x)
    F t - F (2^k) - (I/4*(t:ℝ) + τ * streamWalk 1 x t) =
    I*blockCount m (k+1) t - I/4*(t:ℝ) - τ*streamWalk 1 x t := by
  simp [observed,blockCount]
  ring

theorem dyadic_mass_lower (q : Resets) (hs : ∀ k, q.s k = 2^k+1)
    (m : ℕ → ℕ) (hm : ∀ k, m k ≤ 2^k) (I τ : ℝ) (k : ℕ) :
    canonicalWalk.real {x | 0 < terminalScore m I τ k x} ≤
      maskedMass q (balancedMask m) I 0 (I/4) τ (endpointIndex q hs k) := by
  refine measureReal_mono ?_
  intro x hx
  let u := endpointIndex q hs k
  let P := exactCalendar q u
  let Z := dyadicValue q m I τ u x
  change 0 < score P.test.K P.test.W P.test.J Z.F Z.f Z.S P.test.G
  unfold score
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_left
    (sum_nonneg fun _ _ => profit_nonneg _ _ _ _))
  have ht : 2^(k+1) ∈ P.test.J.times := by
    apply mem_filter.mpr
    change _ ∈ (blockWindow q k).times ∧ 2^(k+1) ≤ (2:ℕ)^(k+1) ∧
      2^(k+1) < (2:ℕ)^(k+1+1) ∧ _
    refine ⟨mem_Icc.mpr ⟨?_,(dyadic_last hs k).ge⟩,le_rfl,
      pow_lt_pow_right₀ (by norm_num) (by omega),?_⟩
    · rw [hs,pow_succ]
      have : (0:ℕ) < 2^k := by positivity
      omega
    · have hh := eligible_long q u
      rw [dyadic_last hs] at hh
      exact hh
  refine lt_of_lt_of_le ?_ (le_peak P.test.J (fun t => Z.f t - Z.S t) ht)
  have he : P.start = 2^k := by change q.s k - 1 = _; rw [hs,Nat.add_sub_cancel]
  let F := observed (observationCount (balancedMask m)) I (√0) (streamWalk 0 x)
  change 0 < F (2^(k+1)) - F P.start -
    (I/4*((2^(k+1):ℕ):ℝ) + τ*streamWalk 1 x (2^(k+1)))
  rw [he]
  unfold F
  have hp := dyadic_prefix m I τ x k (2^(k+1))
  dsimp only at hp
  rw [hp,blockCount_endpoint m hm (by omega),Nat.add_sub_cancel]
  push_cast
  exact hx

theorem dyadic_value_upper (q : Resets) (hs : ∀ k, q.s k = 2^k+1)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 < C)
    (hg : ∀ k : ℕ, q.g (2^(k+1)+1) ≤ B*((k:ℝ)+1))
    (m : ℕ → ℕ) (I τ : ℝ) (x : ℕ → ℝ)
    (h : ∀ k t : ℕ, 2^k < t → t ≤ 2^(k+1) →
        I*blockCount m (k+1) t - I/4*(t:ℝ) - τ*streamWalk 1 x t ≤ C*((k:ℝ)+1))
    (u : Eligible q) :
    value (exactCalendar q u).test (dyadicValue q m I τ u x) ≤
      (B+C) * ((u.val.2:ℝ)+1)^2 := by
  let P := exactCalendar q u
  let Z := dyadicValue q m I τ u x
  let F := observed (observationCount (balancedMask m)) I (√0) (streamWalk 0 x)
  let R := (u.val.2:ℝ)+1
  have hR : 0 < R := by unfold R; positivity
  have hu (k t : ℕ) (ht : t ∈ (blockWindow q k).times) :
      F t - F (q.s k - 1) - Z.S t ≤ C*((k:ℝ)+1) := by
    have hd := mem_Icc.mp ht
    rw [hs,dyadic_last hs] at hd
    rw [hs,Nat.add_sub_cancel]
    exact (dyadic_prefix m I τ x k t).trans_le (h k t hd.1 hd.2)
  have hp (k) (hk : k ∈ P.test.K) :
      profit (P.test.W k) (Z.F k) Z.S (P.test.G k) ≤ (B+C)*R := by
    have hk' : k < u.val.2 := mem_range.mp (mem_filter.mp
      (show k ∈ longBlocks q u.val.2 from hk)).1
    have hle : (k:ℝ)+1 ≤ R := by unfold R; gcongr
    refine profit_le _ _ _ _ _ (by positivity) ?_
    intro t ht
    rw [net_eq_min]
    apply min_le_of_right_le
    change F t - F (q.s k - 1) - Z.S t + q.g (lastDate q k+1) ≤ _
    rw [dyadic_last hs]
    exact (add_le_add (hu k t ht) (hg k)).trans
      (by rw [← add_mul,add_comm C B]; exact mul_le_mul_of_nonneg_left hle (by positivity))
  have hj : peak P.test.J (fun t => Z.f t - Z.S t) ≤ (B+C)*R := by
    obtain ⟨t,ht,he⟩ := peak_witness P.test.J (fun t => Z.f t - Z.S t)
    rw [he]
    exact (hu _ t (mem_filter.mp (show t ∈ eligibleTimes q u.val from ht)).1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) hR.le)
  have hcard : P.test.K.card ≤ u.val.2 :=
    (card_filter_le (range u.val.2) _).trans_eq (card_range _)
  apply (add_le_add (sum_le_sum hp) hj).trans
  rw [sum_const,nsmul_eq_mul]
  have hh : (P.test.K.card:ℝ) ≤ u.val.2 := by exact_mod_cast hcard
  refine (add_le_add (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (B+C)*R)) le_rfl).trans_eq ?_
  unfold R
  ring

end Irregular
