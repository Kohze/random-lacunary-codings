import DiscreteBudget
import ExitCalibration
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Real Set
noncomputable section
namespace Lacunary

variable {a b : ℝ} {l n : ℕ}

private theorem telescoped (F : ℕ → ℝ) (hln : l ≤ n) :
    ∑ j ∈ Finset.Ico l n, (F (j+1)-F j) = F n-F l := by
  rw [Finset.sum_Ico_eq_sub _ hln, Finset.sum_range_sub, Finset.sum_range_sub]
  ring

private theorem start_pos (hl : l = ⌈exp a⌉₊) : 0 < (l:ℝ) :=
  (exp_pos a).trans_le (by rw [hl]; exact Nat.le_ceil _)

theorem tick_log_mem (hl : l = ⌈exp a⌉₊) (hn : n = ⌊exp b⌋₊)
    (j : ℕ) (hj : j ∈ Finset.Icc l n) :
    log (j:ℝ) ∈ Icc a b := by
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
  have hp := (start_pos hl).trans_le (Nat.cast_le.mpr hj₁)
  rw [hl] at hj₁
  rw [hn] at hj₂
  exact ⟨(le_log_iff_exp_le hp).mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj₁)),
    (log_le_iff_le_exp hp).mpr ((Nat.cast_le.mpr hj₂).trans (Nat.floor_le (exp_pos _).le))⟩

private theorem logdiff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ (y-x)/x := by
  rw [← log_div hy.ne' hx.ne',sub_div,div_self hx.ne']
  exact log_le_sub_one_of_pos (by positivity)

theorem tick_step (j : ℕ) (hj : 0 < (j:ℝ)) :
    tick j ≤ log (↑(j+1:ℕ)) - log j ∧
    log (↑(j+1:ℕ)) - log j ≤ 1/(j:ℝ) ∧
    log (↑(j+1:ℕ)) - log j ≤ 2*tick j := by
  have hp : (1:ℝ) ≤ j := by
    have hj' : 0 < j := by exact_mod_cast hj
    exact_mod_cast hj'
  have h₁ := logdiff (show 0 < (j:ℝ)+1 by positivity) hj
  have h₂ := logdiff hj (show 0 < (j:ℝ)+1 by positivity)
  rw [show (j:ℝ) - (j+1) = -1 by ring, neg_div] at h₁
  rw [add_sub_cancel_left] at h₂
  unfold tick
  push_cast
  refine ⟨by linarith, h₂,h₂.trans ?_⟩
  field_simp
  linarith

theorem tick_sum_le (ha : 0 < a) (hl : l = ⌈exp a⌉₊) (hn : n = ⌊exp b⌋₊) (hln : l ≤ n) :
    ∑ j ∈ Finset.Ico l n, tick j ≤ b := by
  refine le_trans (Finset.sum_le_sum (fun j hj => (tick_step j
    ((start_pos hl).trans_le (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1))).1)) ?_
  rw [telescoped (fun i => log i) hln]
  exact (sub_le_self _ (ha.le.trans (tick_log_mem hl hn l (Finset.mem_Icc.mpr
    ⟨le_rfl,hln⟩)).1)).trans (tick_log_mem hl hn n (Finset.mem_Icc.mpr ⟨hln,le_rfl⟩)).2

theorem tick_lipschitz {f : ℝ → ℝ} {D : ℝ}
    (hl : l = ⌈exp a⌉₊) (hn : n = ⌊exp b⌋₊)
    (hD : 0 ≤ D) (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ D * |x-y|)
    (j : ℕ) (hj : j ∈ Finset.Ico l n) :
    |f (log (↑(j+1:ℕ))) - f (log j)| ≤ 2*D * tick j := by
  obtain ⟨hlj,hjn⟩ := Finset.mem_Ico.mp hj
  have hp := (start_pos hl).trans_le (Nat.cast_le.mpr hlj)
  refine (hlip _ (tick_log_mem hl hn (j+1) (Finset.mem_Icc.mpr ⟨by omega,hjn⟩))
    _ (tick_log_mem hl hn j (Finset.Ico_subset_Icc_self hj))).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hp (Nat.cast_le.mpr (Nat.le_succ j))))]
  exact (mul_le_mul_of_nonneg_left (tick_step j hp).2.2 hD).trans_eq (by ring)


private theorem tick_cell {F f : ℝ → ℝ} {A D : ℝ}
    (hl : l = ⌈exp a⌉₊) (hn : n = ⌊exp b⌋₊)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hd : ∀ t ∈ Icc a b, HasDerivAt F (f t) t)
    (hmax : ∀ x ∈ Icc a b, |f x| ≤ A)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ D * |x-y|)
    (j : ℕ) (hj : j ∈ Finset.Ico l n) :
    |f (log j) * tick j - (F (log (↑(j+1:ℕ))) - F (log j))| ≤
      ((D+A)/l) * (log (↑(j+1:ℕ)) - log j) := by
  let x := log (j:ℝ)
  let y := log (↑(j+1:ℕ))
  obtain ⟨hlj,hjn⟩ := Finset.mem_Ico.mp hj
  have h0 := start_pos hl
  have hle : (l:ℝ) ≤ j := Nat.cast_le.mpr hlj
  have hp := h0.trans_le hle
  have hx : x ∈ Icc a b := tick_log_mem hl hn j (Finset.Ico_subset_Icc_self hj)
  have hy : y ∈ Icc a b := tick_log_mem hl hn _ (Finset.mem_Icc.mpr ⟨by omega,hjn⟩)
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hxy : x < y := log_lt_log hp (Nat.cast_lt.mpr (Nat.lt_succ_self j))
  have hpos := sub_pos.mpr hxy
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F f hxy
    (fun z hz => (hd z (hs hz)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (hs (Ioo_subset_Icc_self hz)))
  have hprod : f t * (y-x) = F y-F x := (eq_div_iff hpos.ne').mp he
  obtain ⟨hlow,hup,_⟩ := tick_step j hp
  have hdiff : |tick j - (y-x)| ≤ (y-x)/l := by
    rw [abs_of_nonpos (sub_nonpos.mpr hlow),neg_sub]
    calc
      y-x-tick j ≤ 1/(j:ℝ)-tick j := sub_le_sub hup le_rfl
      _ = tick j / j := by unfold tick; field_simp; ring
      _ ≤ (y-x)/l := div_le_div₀ hpos.le hlow h0 hle
  have hvar : |f x - f t| ≤ D * (1/l) := by
    refine (hlip x hx t (hs (Ioo_subset_Icc_self ht))).trans
      (mul_le_mul_of_nonneg_left ?_ hD)
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ht.1)]
    exact ((sub_le_sub ht.2.le le_rfl).trans hup).trans (one_div_le_one_div_of_le h0 hle)
  change |f x * tick j - (F y-F x)| ≤ ((D+A)/l) * (y-x)
  rw [← hprod,show f x*tick j - f t*(y-x) =
      f x*(tick j-(y-x)) + (f x-f t)*(y-x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hpos]
  exact (add_le_add (mul_le_mul (hmax x hx) hdiff (abs_nonneg _) hA)
    (mul_le_mul_of_nonneg_right hvar hpos.le)).trans_eq (by ring)


/-- Quadrature for a complete discrete window, including both rounded
endpoints. The ceiling may coincide with the floor. No exterior values
of the intensity or its derivatives are used. -/
theorem tick_quadrature {w : ℝ → ℝ} {A D : ℝ} (hw : Continuous w) (ha : 0 < a)
    (hl : l = ⌈exp a⌉₊) (hn : n = ⌊exp b⌋₊) (hln : l ≤ n)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hmax : ∀ x ∈ Icc a b, |intensity w x| ≤ A)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |intensity w x - intensity w y| ≤ D * |x-y|) :
    |(∑ j ∈ Finset.Ico l n, intensity w (log j)*tick j) -
      (∫ v in log a..log b, w v)/log 2| ≤ (3*A+(D+A)*b)/l := by
  let F (t : ℝ) := (∫ v in log a..log t, w v)/log 2
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt F (intensity w x) x := by
    have hp := intervalIntegral.integral_hasDerivAt_right
      (hw.intervalIntegrable (log a) (log x))
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
    simpa only [F,intensity,Function.comp_def,div_eq_mul_inv] using
      (hp.comp x (Real.hasDerivAt_log (ha.trans_le hx.1).ne')).div_const (log 2)
  have h₀ := start_pos hl
  have hx := tick_log_mem hl hn l (Finset.mem_Icc.mpr ⟨le_rfl,hln⟩)
  have hy := tick_log_mem hl hn n (Finset.mem_Icc.mpr ⟨hln,le_rfl⟩)
  have hlen : log (n:ℝ)-log (l:ℝ) ≤ b :=
    (sub_le_self _ (ha.le.trans hx.1)).trans hy.2
  have hsum := Finset.sum_le_sum (tick_cell hl hn hA hD hd hmax hlip)
  rw [← Finset.mul_sum,telescoped (fun i => log i) hln] at hsum
  have hi := (Finset.abs_sum_le_sum_abs _ _).trans
    (hsum.trans (mul_le_mul_of_nonneg_left hlen (by positivity)))
  rw [Finset.sum_sub_distrib,telescoped (fun i => F (log i)) hln] at hi
  have hab := hx.1.trans hx.2
  have hF (x : ℝ) (hx' : x ∈ Icc a b) (y : ℝ) (hy' : y ∈ Icc a b) :
      |F x-F y| ≤ A*|x-y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := F) (f' := intensity w) (C := A)
        (fun t ht => (hd t ht).hasDerivWithinAt)
        (fun t ht => by simpa only [Real.norm_eq_abs] using hmax t ht) hy' hx'
  have hl' : (l:ℝ) < exp a + 1 := by rw [hl]; exact Nat.ceil_lt_add_one (exp_pos _).le
  have hn' : exp b < (n:ℝ)+1 := by rw [hn]; exact Nat.lt_floor_add_one _
  have he := exp_pos a
  have he₁ := one_le_exp_iff.mpr ha.le
  have hle : (l:ℝ) ≤ n := Nat.cast_le.mpr hln
  have hL : |log (l:ℝ)-a| ≤ 2/l := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have h := logdiff he h₀
    rw [log_exp] at h
    exact h.trans ((div_le_div_of_nonneg_right (show (l:ℝ)-exp a ≤ 1 by linarith) he.le).trans
      ((div_le_div_iff₀ he h₀).mpr (by linarith)))
  have hR : |b-log (n:ℝ)| ≤ 1/l := by
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
    have h := logdiff (h₀.trans_le hle) (exp_pos b)
    rw [log_exp] at h
    exact h.trans (div_le_div₀ zero_le_one (by linarith) h₀ hle)
  have h₁ := (hF _ hx a ⟨le_rfl,hab⟩).trans (mul_le_mul_of_nonneg_left hL hA)
  have h₂ := (hF b ⟨hab,le_rfl⟩ _ hy).trans (mul_le_mul_of_nonneg_left hR hA)
  rw [show F a = 0 by simp [F]] at h₁
  change |(∑ j ∈ Finset.Ico l n, intensity w (log j)*tick j) - F b| ≤ _
  rw [show (3*A+(D+A)*b)/l = (D+A)/(l:ℝ)*b + A*(2/l)+A*(1/l) by ring]
  rw [abs_le] at hi h₁ h₂ ⊢
  constructor <;> linarith only [hi,h₁,h₂]

end Lacunary
