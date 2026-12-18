import CalibratedWindow
import TickLocal
open Real Set MeasureTheory
noncomputable section
namespace Lacunary.WindowData
variable {w : ℝ → ℝ} {c K k M D R T a b : ℝ} {l n : ℕ}
    (F : WindowData w c K k M D R T a b l n)
include F

lemma certificate {e : ℕ → ℝ} (he : ∀ j, |e j| ≤ K/log T) :
    ExitBounds R l n (wall w e) (fun j => intensity w (log j)) (√(log T))
      (3*√(log T)) (2*T) (lossA M T) (2*D*(log T)^2/T^2) T (1/T)
      (lossR k T) (windowQ w a b) (lossQ M D T) := by
  have ht := F.tp
  have hD := F.hD
  have hA := F.apos
  have hD' : 0 ≤ D*(log T)^2/T^2 := by positivity
  have hlip := fun x (hx : x ∈ Icc a b) y (hy : y ∈ Icc a b) =>
    F.sch.ilipschitz x (F.sub hx) y (F.sub hy)
  have hmax (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ intensity w x ∧ intensity w x ≤ lossA M T :=
    ⟨(one_div_pos.mpr ht).le.trans (F.sch.low x (F.sub hx)), F.sch.high x (F.sub hx)⟩
  have hu : 1 ≤ 3*√(log T) := by
    have h := sqrt_le_sqrt F.hL
    rw [sqrt_one] at h
    linarith
  refine ⟨Nat.cast_pos.mp F.lp,F.hln,sqrt_nonneg _,hu,F.hR,by positivity,hA,by positivity,
    F.drift,by positivity,F.rpos,F.small,F.rare,
    window_nonneg F.ap F.hab (fun v hv => (F.reg v hv).1),?_,F.height he,
    fun j hj => hmax _ (tick_log_mem F.hl F.hn j hj),?_,
    (tick_sum_le F.ap F.hl F.hn F.hln).trans F.hb,?_⟩
  · intro j hj
    have hx : |wall w e j - ouBarrier w (log j)| ≤ (K+1)/log T := by
      rw [wall,add_sub_cancel_left]
      exact (he j).trans (div_le_div_of_nonneg_right (by linarith) F.logp.le)
    have h := F.calibrated (F.sub (tick_log_mem F.hl F.hn j hj)) hx
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro j hj
    rw [show 2*D*(log T)^2/T^2 = 2*(D*(log T)^2/T^2) by ring]
    exact tick_lipschitz F.hl F.hn hD' hlip j hj
  · have h := tick_quadrature_local (w := w) (fun v hv => (F.reg v hv).2)
      F.ap F.hl F.hn F.hln hA hD' (fun x hx => by
        rw [abs_of_nonneg (hmax x hx).1]
        exact (hmax x hx).2) hlip
    exact h.trans (div_le_div₀ (by positivity) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left F.hb (add_nonneg hD' hA))) ht F.large)

lemma total_bound {e : ℕ → ℝ} (he : ∀ j, |e j| ≤ K/log T) :
    windowQ w a b ≤ lossY M T := by
  have G := F.certificate he
  have h := (abs_le.mp G.quad).1
  have hh : (∑ j ∈ Finset.Ico l n, intensity w (log j) * tick j) ≤ lossA M T*T := by
    apply le_trans _ (mul_le_mul_of_nonneg_left G.elapsed F.apos)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (G.intensity j (Finset.Ico_subset_Icc_self hj)).2 (by unfold tick; positivity)
  have eq : lossA M T * T = M * log (log T) := div_mul_cancel₀ _ F.tp.ne'
  unfold lossY
  linarith [F.qbound]

theorem squeeze {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (W : StandardWalk P Z R) {e : ℕ → ℝ} (he : ∀ j, |e j| ≤ K/log T) :
    exp (-(2*lossQ M D T + 6*lossR k T*lossY M T) -
        8*lossA M T*(lossY M T + lossQ M D T)) -
        lossValue R M D T*exp (lossY M T) ≤
      massAt P Z (wall w e) l n * exp (windowQ w a b) ∧
    massAt P Z (wall w e) l n * exp (windowQ w a b) ≤
      exp (2*lossQ M D T + 6*lossR k T*lossY M T) + lossValue R M D T*exp (lossY M T) := by
  have h := killed_walk_bounds W (F.certificate he)
  have hq := F.total_bound he
  have hA := F.apos
  have hr := F.rpos
  have ht := F.tp
  have hd := F.hD
  have hl : 0 ≤ lossValue R M D T := by
    unfold lossValue discreteLoss tailCost
    positivity
  have h₁ := mul_le_mul_of_nonneg_left hq (show 0 ≤ 6*lossR k T by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hq (show 0 ≤ 8*lossA M T by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hq) hl
  exact ⟨le_trans (sub_le_sub (exp_le_exp.mpr (by linarith only [h₁,h₂])) h₃) h.1,
    h.2.trans (add_le_add (exp_le_exp.mpr (add_le_add le_rfl h₁)) h₃)⟩

end Lacunary.WindowData
