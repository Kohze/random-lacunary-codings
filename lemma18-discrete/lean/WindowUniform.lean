import ScheduleBounds
import SmallJump
import LossLimits
import CalibratedWindow
open Real Filter
noncomputable section
namespace Lacunary

lemma rounded_order {a b : ℝ} (ha : 0 ≤ a) (hab : 1 ≤ b-a) :
    ⌈exp a⌉₊ ≤ ⌊exp b⌋₊ := by
  rw [Nat.le_floor_iff (exp_pos _).le]
  refine (Nat.ceil_lt_add_one (exp_pos a).le).le.trans ?_
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
  rw [← exp_add,add_sub_cancel] at h
  nlinarith [one_le_exp_iff.mpr ha]

theorem uniform_windows {w w' : ℝ → ℝ} {c C K R : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 0 < C) (hK : 0 ≤ K) (hR : 0 < R)
    (hw : ∀ᶠ x in atTop, 1 ≤ w x ∧ w x ≤ C * log x ∧
      HasDerivAt w (w' x) x ∧ |w' x| ≤ C*x^2) :
    ∃ M D : ℝ, ∀ᶠ T in atTop, ∀ a b : ℝ, c*T ≤ a → 1 ≤ b-a → b ≤ T →
      WindowData w c K (4*(K+1)) M D R T a b ⌈exp a⌉₊ ⌊exp b⌋₊ := by
  have hk : 0 < 4*(K+1) := by positivity
  obtain ⟨M,D,hM,hD,hs⟩ := schedule_bounds hc hc' hC hk hw
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 hw
  have hlt : Tendsto (fun T : ℝ => log (c*T)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  refine ⟨M,D,?_⟩
  filter_upwards [hs, eventual_small_jump hc hR, loss_eventually M D hk,
    eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (R^2)),
    hlt.eventually (eventually_ge_atTop x₀)] with T hsch hj hsmall hT hL hbig hreg
  intro a b ha hab hb
  have hp := mul_pos hc (zero_lt_one.trans hT)
  have hinc : R ≤ 3*√(log T) := by
    have h := sqrt_le_sqrt hbig
    rw [sqrt_sq hR.le] at h
    linarith
  obtain ⟨hd,hj',hl⟩ := hj ⌈exp a⌉₊ ((exp_le_exp.mpr ha).trans (Nat.le_ceil _))
  obtain ⟨hr,hr',hrare,hsize,hq⟩ := hsmall
  refine ⟨hsch,le_rfl,hK,hT,hL,hR,hinc,hM,hD,hc,ha,by linarith,hb,rfl,rfl,
    rounded_order (hp.le.trans ha) hab,hl,hd,hj',hr,hr',hrare,hsize,hq,?_⟩
  intro v hv
  have h := hx₀ v (hreg.trans ((log_le_log hp ha).trans hv))
  exact ⟨h.1,h.2.2.1.continuousAt⟩

end Lacunary
