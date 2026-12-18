import KilledWalk
import ScheduleData
import TickQuadrature
import LossData
open Real Set
noncomputable section
namespace Lacunary

structure WindowData (w : ℝ → ℝ) (c K k M D R T a b : ℝ) (l n : ℕ) : Prop where
  sch : ScheduleBounds w c k M D T
  hk : 4*(K+1) ≤ k
  hK : 0 ≤ K
  hT : 1 < T
  hL : 1 ≤ log T
  hr0 : 0 < R
  hR : R ≤ 3*√(log T)
  hM : 0 < M
  hD : 0 < D
  hc : 0 < c
  ha : c*T ≤ a
  hab : a ≤ b
  hb : b ≤ T
  hl : l = ⌈exp a⌉₊
  hn : n = ⌊exp b⌋₊
  hln : l ≤ n
  large : T ≤ (l:ℝ)
  drift : driftBound (3*√(log T)) l ≤ 1/T
  step : 1 / (l:ℝ) + 2*R * (1 / √(l:ℝ)) ≤ 1 / log T
  rpos : 0 ≤ lossR k T
  small : lossR k T ≤ 1/6
  rare : 2*lossA M T ≤ 1/2
  size : 6*(3*√(log T))*lossA M T ≤ lossR k T
  qbound : lossQ M D T ≤ log (log T)
  reg : ∀ v ≥ log a, 1 ≤ w v ∧ ContinuousAt w v

def wall (w : ℝ → ℝ) (e : ℕ → ℝ) (j : ℕ) := ouBarrier w (log j) + e j
def windowQ (w : ℝ → ℝ) (a b : ℝ) := (∫ v in log a..log b, w v) / log 2

namespace WindowData
variable {w : ℝ → ℝ} {c K k M D R T a b : ℝ} {l n : ℕ}
    (F : WindowData w c K k M D R T a b l n)
include F

lemma tp : 0 < T := zero_lt_one.trans F.hT
lemma lp : 0 < (l:ℝ) := F.tp.trans_le F.large
lemma ap : 0 < a := (mul_pos F.hc F.tp).trans_le F.ha
lemma logp : 0 < log T := zero_lt_one.trans_le F.hL
lemma apos : 0 ≤ lossA M T := div_nonneg (mul_nonneg F.hM.le (log_nonneg F.hL)) F.tp.le
lemma sub {s : ℝ} (hs : s ∈ Icc a b) : s ∈ Icc (c*T) T := ⟨F.ha.trans hs.1,hs.2.trans F.hb⟩

lemma calibrated {s x : ℝ} (hs : s ∈ Icc (c*T) T)
    (hx : |x - ouBarrier w s| ≤ (K+1)/log T) :
    √(log T) ≤ x ∧ x ≤ 3*√(log T) ∧ ouPotential x ≤ 2*T ∧
    |intensity w s * ouPotential x - 1| ≤ 3*lossR k T := by
  have hp := (mul_pos F.hc F.tp).trans_le hs.1
  have hlog := F.sch.log_range s hs
  have hL := F.logp
  have hls : 0 < log s := (half_pos hL).trans_le hlog.1
  have hk : 4 ≤ k := by linarith [F.hk,F.hK]
  have hx' := abs_le.mp (hx.trans (div_le_div_of_nonneg_right
    (show K+1 ≤ k by linarith [F.hk,F.hK]) hL.le))
  have lo : √(log T) ≤ x := by linarith [F.sch.lower s hs]
  have hi : x ≤ 3*√(log T) := by linarith [F.sch.upper s hs]
  have hd : |x - ouBarrier w s| ≤ k/(4*log s) := by
    refine hx.trans ((div_le_div_iff₀ hL (by positivity)).mpr ?_)
    rw [show (K+1)*(4*log s) = 4*(K+1)*log s by ring]
    exact mul_le_mul F.hk hlog.2 hls.le (by linarith)
  have hr : 10*(k/√(log s)) ≤ lossR k T := by
    have hsqrt : √(log T) ≤ 2*√(log s) := by
      nlinarith [sq_sqrt hL.le,sq_sqrt hls.le,sqrt_nonneg (log s),hlog.1]
    unfold lossR
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ k by linarith)]
  have hl := F.sch.low s hs
  have hp' := (one_div_pos.mpr F.tp).trans_le hl
  have hsize : 6*x*intensity w s ≤ lossR k T :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num)) (F.sch.high s hs)
      hp'.le (by positivity)).trans F.size
  have h := calibrate_height (fun _ => ouPotential_error) hp (F.sch.level s hs) hk
    (F.sch.correction s hs) (F.sch.growth s hs).1 (F.sch.growth s hs).2 hd hr
    (F.small.trans (by norm_num)) hsize
  refine ⟨lo,hi,?_,h⟩
  apply le_of_mul_le_mul_left _ hp'
  have h' := (div_le_iff₀ F.tp).mp hl
  linarith [(abs_le.mp h).2,F.small]

lemma height {e : ℕ → ℝ} (he : ∀ j, |e j| ≤ K/log T)
    (j : ℕ) (hj : j ∈ Finset.Ico l n) (x : ℝ)
    (hx : wall w e (j+1) < x) (hx' : x ≤ wall w e j + 2*R*jump j) :
    |intensity w (log j) * ouPotential x - 1| ≤ 3*lossR k T := by
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  have hs := F.sub (tick_log_mem F.hl F.hn j (Finset.Ico_subset_Icc_self hj))
  have ht := F.sub (tick_log_mem F.hl F.hn (j+1) (Finset.mem_Icc.mpr ⟨by omega,hj₂⟩))
  have hlj : (l:ℝ) ≤ j := Nat.cast_le.mpr hj₁
  have step' := tick_step j (F.lp.trans_le hlj)
  have hdt := step'.2.1.trans (one_div_le_one_div_of_le F.lp hlj)
  have hb' := F.sch.blipschitz _ ht _ hs
  rw [abs_of_nonneg ((show 0 ≤ tick j by unfold tick; positivity).trans step'.1)] at hb'
  have hr := F.hr0
  have hinc := mul_le_mul_of_nonneg_left
    (jump_le (Nat.cast_pos.mp F.lp) hj₁) (show 0 ≤ 2*R by positivity)
  have hjp := mul_nonneg (show 0 ≤ 2*R by positivity) (jump_unit j).1.le
  refine (F.calibrated (x := x) hs ?_).2.2.2
  rw [add_div, abs_le]
  unfold wall at hx hx'
  constructor
  · linarith [(abs_le.mp (he (j+1))).1,(abs_le.mp hb').1,F.step]
  · linarith [(abs_le.mp (he j)).2,F.step,one_div_pos.mpr F.lp]

end WindowData
end Lacunary
