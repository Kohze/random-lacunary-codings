import GaussianCells

open Real
noncomputable section
namespace Irregular

/-- The variance discrepancy controls both orientations of the log-clock
    error, even when the two clocks agree. -/
theorem barrier_clock_error {C V W R : ℝ} (hC : 1 ≤ C) (hV : 0 < V) (hW : 0 < W)
    (hcomp : W ≤ C*V) (hd : |V-W| * R^2 ≤ C*W) :
    |log V - log W| * R^2 ≤ C^2 := by
  have hC0 : 0 ≤ C := by linarith
  have h1 : |V-W| * R^2 ≤ C^2 * W := hd.trans
    (mul_le_mul_of_nonneg_right (by nlinarith) hW.le)
  have h2 : |W-V| * R^2 ≤ C^2 * V := by
    rw [abs_sub_comm, sq C, mul_assoc]
    exact hd.trans (mul_le_mul_of_nonneg_left hcomp hC0)
  have aux (X Y : ℝ) (hx : 0 < X) (hy : 0 < Y) (h : |X-Y| * R^2 ≤ C^2 * Y) :
      (log X - log Y) * R^2 ≤ C^2 := by
    rw [← Real.log_div hx.ne' hy.ne']
    apply (mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hx hy))
      (sq_nonneg R)).trans
    rw [div_sub_one hy.ne', div_mul_eq_mul_div, div_le_iff₀ hy]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg R)).trans h
  rw [← abs_of_nonneg (sq_nonneg R), ← abs_mul, abs_le]
  exact ⟨by linarith only [aux W V hW hV h2], aux V W hV hW h1⟩

theorem barrier_clipped_square (B V : ℝ) (hV : 0 < V) :
    (max (B / √V) 0)^2 = (max B 0)^2 / V := by
  have h := max_div_div_right (Real.sqrt_nonneg V) B 0
  rw [zero_div] at h
  rw [h, div_pow, Real.sq_sqrt hV.le]

/-- Perturb the numerator first at variance V. The remaining denominator
    correction is proportional to the baseline squared positive height. -/
theorem barrier_height_error {C B e V W R : ℝ} (hC : 1 ≤ C) (hV : 0 < V) (hW : 0 < W)
    (hR : 1 ≤ R) (hB : |B| ≤ C * √W * R) (he : |e| * R ≤ C * √W)
    (hcomp : W ≤ C * V) (hd : |V-W| * R^2 ≤ C * W) :
    |(max ((B+e)/√V) 0)^2 - (max (B/√W) 0)^2| ≤ 3*C^3 + C^4 ∧
      (max (B/√W) 0)^2 ≤ C^2 * R^2 := by
  have hC0 : 0 ≤ C := by linarith
  have he' : |e| ≤ C * √W * R :=
    ((le_mul_of_one_le_right (abs_nonneg _) hR).trans he).trans
      (le_mul_of_one_le_right (by positivity) hR)
  have hnum : |(max (B+e) 0)^2 - (max B 0)^2| ≤ 3*C^2*W := by
    apply (cell_height_product B (B+e)).trans
    rw [add_sub_cancel_left]
    have hu : |B+e| + |B| ≤ 3*(C * √W * R) := by
      linarith only [abs_add_le B e, hB, he']
    calc
      _ ≤ |e| * (3*(C * √W * R)) := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
      _ = |e| * R * (3*C * √W) := by ring
      _ ≤ C * √W * (3*C * √W) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = 3*C^2*W := by rw [show C * √W * (3*C * √W) = 3*C^2*(√W)^2 by ring, Real.sq_sqrt hW.le]
  have hbase : (max B 0)^2 / W ≤ C^2 * R^2 := by
    rw [div_le_iff₀ hW]
    have hh := (max_le (le_abs_self B) (abs_nonneg B)).trans hB
    apply (pow_le_pow_left₀ (le_max_right B 0) hh 2).trans_eq
    rw [mul_pow, mul_pow, Real.sq_sqrt hW.le]
    ring
  have hfirst : |(max (B+e) 0)^2 / V - (max B 0)^2 / V| ≤ 3*C^3 := by
    rw [← sub_div, abs_div, abs_of_pos hV, div_le_iff₀ hV]
    apply hnum.trans
    exact (mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ 3*C^2)).trans_eq (by ring)
  have hsecond : |(max B 0)^2 / V - (max B 0)^2 / W| ≤ C^4 := by
    have hid : (max B 0)^2 / V - (max B 0)^2 / W =
        ((max B 0)^2 / W) * (W - V) / V := by field_simp
    rw [hid, abs_div, abs_of_pos hV, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (max B 0)^2 / W),
      abs_sub_comm, div_le_iff₀ hV]
    calc
      _ ≤ C^2 * R^2 * |V-W| := mul_le_mul_of_nonneg_right hbase (abs_nonneg _)
      _ = C^2 * (|V-W| * R^2) := by ring
      _ ≤ C^2 * (C * W) := mul_le_mul_of_nonneg_left hd (sq_nonneg C)
      _ ≤ C^2 * (C * (C * V)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomp hC0) (sq_nonneg C)
      _ = _ := by ring
  rw [barrier_clipped_square _ _ hV, barrier_clipped_square _ _ hW]
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add hfirst hsecond), hbase⟩

/-- A simultaneous bound for the three errors in gaussian_cells_iff.
    R may vary from date to date. Neither numerator has a sign restriction. -/
theorem barrier_error {C : ℝ} (hC : 1 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (B e V W R : ℝ), 0 < V → 0 < W → 1 ≤ R →
      |B| ≤ C * √W * R → |e| * R ≤ C * √W → W ≤ C * V → |V-W| * R^2 ≤ C * W →
      let z := B/√W
      let v := (B+e)/√V
      |(max v 0)^2 - (max z 0)^2| ≤ D ∧
      (cellLevel v : ℝ) * |log V-log W| ≤ D ∧
      (cellLevel z : ℝ) * |log V-log W| ≤ D := by
  let H := 3*C^3 + C^4
  let M := 1+C^2+H
  have hC0 : 0 ≤ C := by linarith
  have hH : 0 ≤ H := by unfold H; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨H + M*C^2, by positivity, ?_⟩
  intro B e V W R hV hW hR hB he hcomp hd
  dsimp only
  obtain ⟨hheight,hbase⟩ := barrier_height_error hC hV hW hR hB he hcomp hd
  have hclock := barrier_clock_error hC hV hW hcomp hd
  have hR2 : 1 ≤ R^2 := one_le_pow₀ hR
  have hmax : C^2 * R^2 + H ≤ M * R^2 := by
    unfold M
    linarith only [hR2, le_mul_of_one_le_right hH hR2]
  have hlevel (u : ℝ) (hu : (max u 0)^2 ≤ C^2 * R^2 + H) :
      (cellLevel u : ℝ) * |log V-log W| ≤ H + M*C^2 := by
    have hl : (cellLevel u : ℝ) ≤ M * R^2 := by
      rw [cellLevel, Int.cast_max, Int.cast_one]
      refine max_le ?_ ((Int.floor_le _).trans (hu.trans hmax))
      exact hR2.trans (le_mul_of_one_le_left (sq_nonneg R)
        (by unfold M; linarith [sq_nonneg C]))
    apply le_add_of_nonneg_of_le hH
    apply (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans
    rw [mul_assoc, mul_comm (R^2)]
    exact mul_le_mul_of_nonneg_left hclock hM
  exact ⟨hheight.trans (le_add_of_nonneg_right (by positivity)),
    hlevel _ (by unfold H; linarith only [(abs_le.mp hheight).2, hbase]),
    hlevel _ (hbase.trans (le_add_of_nonneg_right hH))⟩

end Irregular
