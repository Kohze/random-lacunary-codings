import ScheduleData
open Real Set Filter
noncomputable section
namespace Lacunary

private theorem intensity_continuity {w w' : ℝ → ℝ} {c C T : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hC : 0 < C) (hL : 1 ≤ log T)
    (hder : ∀ t ∈ Icc (c*T) T, HasDerivAt w (w' (log t)) (log t) ∧
        |w' (log t)| ≤ C*(log T)^2)
    (hbound : ∀ t ∈ Icc (c*T) T, 1 ≤ w (log t) ∧ w (log t) ≤ log t)
    {x y : ℝ} (hx : x ∈ Icc (c*T) T) (hy : y ∈ Icc (c*T) T) :
    |intensity w x - intensity w y| ≤ (((C+1)/c^2/log 2)*(log T)^2/T^2)*|x-y| := by
  let f (x : ℝ) := w (log x) / x
  let g (x : ℝ) := (w' (log x) - w (log x)) / x^2
  have ha : 0 < c*T := by positivity
  have hf (t : ℝ) (ht : t ∈ Icc (c*T) T) : HasDerivAt f (g t) t := by
    have hp := (ha.trans_le ht.1).ne'
    have h := ((hder t ht).1.comp t (Real.hasDerivAt_log hp)).div (hasDerivAt_id t) hp
    simpa only [f, g, Pi.div_def, Function.comp_def, id_eq, mul_assoc,
      inv_mul_cancel₀ hp, mul_one] using h
  have hg (t : ℝ) (ht : t ∈ Icc (c*T) T) :
      |g t| ≤ ((C+1)*(log T)^2)/(c*T)^2 := by
    have h1 : |w (log t)| ≤ (log T)^2 := by
      rw [abs_of_nonneg (by linarith [(hbound t ht).1] : 0 ≤ w (log t))]
      exact ((hbound t ht).2.trans (log_le_log (ha.trans_le ht.1) ht.2)).trans
        (by nlinarith)
    have h2 := (hder t ht).2
    have h3 : |w' (log t) - w (log t)| ≤ (C+1)*(log T)^2 :=
      (abs_sub _ _).trans (by linarith)
    unfold g
    rw [abs_div, abs_of_nonneg (sq_nonneg t)]
    exact div_le_div₀ (by positivity) h3 (by positivity)
      (pow_le_pow_left₀ ha.le ht.1 2)
  have hh : |f x - f y| ≤ ((C+1)*(log T)^2)/(c*T)^2*|x-y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (c*T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (f' := g) (C := ((C+1)*(log T)^2)/(c*T)^2)
        (fun t ht => (hf t ht).hasDerivWithinAt)
        (fun t ht => by simpa only [Real.norm_eq_abs] using hg t ht) hy hx
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  unfold intensity
  rw [← sub_div,abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right hh hp.le).trans_eq (by ring)

private theorem log_le_root {x : ℝ} (hx : 0 < x) : log x ≤ √x := by
  have ht := sqrt_pos_of_pos hx
  have h := log_le_sub_one_of_pos (show 0 < √x / 2 by positivity)
  rw [log_div ht.ne' (by norm_num), log_sqrt hx.le] at h
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

private theorem barrier_bounds {w : ℝ → ℝ} {L s k : ℝ}
    (hL : 64 ≤ L) (hk : k ≤ L) (hlo : 7*L/8 ≤ log s) (hhi : log s ≤ L)
    (hc : |ouConstant| ≤ √(log s)) (hw : 1 ≤ w (log s) ∧ w (log s) ≤ log s) :
    √L ≤ ouBarrier w s - k/L ∧ ouBarrier w s + k/L ≤ 3*√L := by
  have hL' : 0 < L := by linarith
  have hs : 0 < log s := by linarith
  have hl : log (log s) ≤ √L := (log_le_root hs).trans (sqrt_le_sqrt hhi)
  have hw' := log_le_log (show 0 < w (log s) by linarith [hw.1]) hw.2
  have hw0 := log_nonneg hw.1
  obtain ⟨hcl,hcu⟩ := abs_le.mp (hc.trans (sqrt_le_sqrt hhi))
  have h8 : 8 ≤ √L := (le_sqrt (by norm_num) hL'.le).mpr (by linarith)
  have hsquare := sq_sqrt hL'.le
  have hk' : k/L ≤ 1 := (div_le_iff₀ hL').mpr (by linarith)
  let r := 2*log s + log (log s) - 2*log (w (log s)) + ouConstant
  have h₁ : (√L+1)^2 ≤ r := by
    unfold r
    nlinarith [sq_nonneg (√L-8)]
  have h₂ : r ≤ (2*√L)^2 := by
    unfold r
    nlinarith [sq_nonneg (√L-1)]
  have l := (le_sqrt (by positivity : 0 ≤ √L+1) ((sq_nonneg _).trans h₁)).mpr h₁
  have u := (sqrt_le_left (by positivity : 0 ≤ 2*√L)).mpr h₂
  change √L ≤ √r - k/L ∧ √r + k/L ≤ 3*√L
  constructor <;> linarith

private theorem eventual_slope {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ T : ℝ in atTop, 3 + 2*(C*(log T)^2) ≤ c*T := by
  have h := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)).bound
    (show 0 < c/(4*C) by positivity)
  filter_upwards [h,eventually_ge_atTop (6/c)] with T ht hT
  have hp : 0 < T := (show 0 < 6/c by positivity).trans_le hT
  rw [norm_eq_abs,norm_eq_abs,rpow_natCast,rpow_one,abs_of_pos hp,abs_of_nonneg (sq_nonneg _)] at ht
  have hb := (div_le_iff₀ hc).mp hT
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 4*C)] at ht
  linarith

/-- Growth and derivative controls imposed only on a tail yield
simultaneous estimates on every point of the macroscopic window. -/
theorem schedule_bounds {w w' : ℝ → ℝ} {c C k : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 0 < C) (hk : 0 < k)
    (hw : ∀ᶠ x in atTop, 1 ≤ w x ∧ w x ≤ C * log x ∧ HasDerivAt w (w' x) x ∧ |w' x| ≤ C*x^2) :
    ∃ M D : ℝ, 0 < M ∧ 0 < D ∧ ∀ᶠ T in atTop, ScheduleBounds w c k M D T := by
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨C/c/log 2,(C+1)/c^2/log 2,by positivity,by positivity,?_⟩
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 hw
  have hlt : Tendsto (fun T : ℝ => log (c*T)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop (k+k)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (-8*log c)),
    hlt.eventually (eventually_ge_atTop x₀), hlt.eventually (eventually_ge_atTop 64),
    hlt.eventually (eventually_ge_atTop (C^2)), hlt.eventually (eventually_ge_atTop ((2*k)^2)),
    hlt.eventually (eventually_ge_atTop (|ouConstant|^2)), eventual_slope hc hC]
    with T hT hkT hcl hx ha hcs hks hos hslope
  have hh : 0 < c*T := by positivity
  have hcT : c*T ≤ T := mul_le_of_le_one_left hT.le hc'
  have hL : 64 ≤ log T := ha.trans (log_le_log hh hcT)
  have hL' : 1 ≤ log T := by linarith
  have lower (s : ℝ) (h : s ∈ Icc (c*T) T) : log (c*T) ≤ log s :=
    log_le_log hh h.1
  have lower' (s : ℝ) (h : s ∈ Icc (c*T) T) : 7*log T/8 ≤ log s := by
    have hu := lower s h
    rw [log_mul hc.ne' hT.ne'] at hu
    linarith
  have upper (s : ℝ) (h : s ∈ Icc (c*T) T) : log s ≤ log T :=
    log_le_log (hh.trans_le h.1) h.2
  have pos (s : ℝ) (h : s ∈ Icc (c*T) T) : 0 < log s := by
    linarith [lower s h]
  have basic (s : ℝ) (h : s ∈ Icc (c*T) T) := hx₀ _ (hx.trans (lower s h))
  have corr : |ouConstant| ≤ √(log (c*T)) :=
    (le_sqrt (abs_nonneg _) (by linarith)).mpr hos
  have correction (s : ℝ) (h : s ∈ Icc (c*T) T) : |ouConstant| ≤ √(log s) :=
    corr.trans (sqrt_le_sqrt (lower s h))
  have growth (s : ℝ) (h : s ∈ Icc (c*T) T) : 1 ≤ w (log s) ∧ w (log s) ≤ log s := by
    obtain ⟨hl,hu,_⟩ := basic s h
    have hss := pos s h
    have hsr := (le_sqrt hC.le hss.le).mpr (hcs.trans (lower s h))
    refine ⟨hl,hu.trans ?_⟩
    calc C * log (log s) ≤ C * √(log s) := mul_le_mul_of_nonneg_left (log_le_root hss) hC.le
         _ ≤ √(log s) * √(log s) := mul_le_mul_of_nonneg_right hsr (sqrt_nonneg _)
         _ = log s := Real.mul_self_sqrt hss.le
  have der (s : ℝ) (h : s ∈ Icc (c*T) T) : HasDerivAt w (w' (log s)) (log s) ∧
      |w' (log s)| ≤ C*(log T)^2 := by
    obtain ⟨hd,hu⟩ := (basic s h).2.2
    exact ⟨hd,hu.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos s h).le (upper s h) 2) hC.le)⟩
  let B : BarrierSegment w (c*T) T :=
    ⟨w',C*(log T)^2,hh,ha,corr,by positivity,growth,der⟩
  have hsl : B.slope ≤ 1 := by
    have h1 : 1 ≤ √(log (c*T)) := (le_sqrt zero_le_one (by linarith)).mpr (by linarith)
    change (3+2*(C*(log T)^2))/(c*T)/√(log (c*T)) ≤ 1
    exact (div_le_iff₀ (zero_lt_one.trans_le h1)).mpr
      (((div_le_one hh).mpr hslope).trans (by linarith))
  have hbar (s : ℝ) (h : s ∈ Icc (c*T) T) :=
    barrier_bounds hL ((le_add_of_nonneg_right hk.le).trans hkT) (lower' s h) (upper s h) (correction s h) (growth s h)
  refine ⟨?_,?_,?_,?_,correction,fun s hs => hks.trans (lower s hs),growth,
    fun s hs => (hbar s hs).1,fun s hs => (hbar s hs).2,?_⟩
  · intro s h
    have hh' := hh.trans_le h.1
    have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hw1 := (growth s h).1
    have hw0 : 0 ≤ w (log s) := by linarith
    unfold intensity
    exact le_trans (div_le_div₀ hw0 hw1 hh' h.2)
      (le_div_iff₀ h2 |>.mpr (mul_le_of_le_one_right (div_nonneg hw0 hh'.le) hlog))
  · intro s h
    have hu := (basic s h).2.1.trans
      (mul_le_mul_of_nonneg_left (log_le_log (pos s h) (upper s h)) hC.le)
    have hp := log_nonneg hL'
    unfold intensity
    exact (div_le_div_of_nonneg_right (div_le_div₀ (by positivity) hu hh h.1) h2.le).trans_eq
      (by ring)
  · exact fun _ hs _ ht => intensity_continuity hc hT hC hL' der growth hs ht
  · exact fun _ hs _ ht => (B.lipschitz hs ht).trans (mul_le_of_le_one_left (abs_nonneg _) hsl)
  · exact fun s h => ⟨by linarith [lower' s h],upper s h⟩

end Lacunary
