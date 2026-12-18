import BlockCells
import BarrierError
import RoughRates

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

theorem rough_variance (N : ℕ → ℕ) (hle : ∀ t, N t ≤ t) (a τ θ : ℝ)
    {t b : ℕ} {C r : ℝ} (hc : 0 ≤ C) (hr : 1 ≤ r) (hr5 : r^5 ≤ √(t:ℝ))
    (hb : (b:ℝ) ≤ C * √(t:ℝ) * r) (hn : |(N t:ℝ)-θ*t| ≤ C*√(t:ℝ)*r) :
    |blockVariance N b a τ t - (a^2*θ+τ^2)*t| *r^2 ≤ 2*a^2*C*t := by
  have hu : (N (min b t):ℝ) ≤ C*√(t:ℝ)*r :=
    (Nat.cast_le.mpr ((hle _).trans (min_le_left b t))).trans hb
  have ha := (abs_sub ((N t:ℝ) - θ*t) (N (min b t):ℝ))
  rw [abs_of_nonneg (Nat.cast_nonneg (N (min b t)) : 0 ≤ (N (min b t):ℝ))] at ha
  have he : blockVariance N b a τ t - (a^2*θ+τ^2)*t =
      a^2 * (((N t:ℝ) - θ*t) - N (min b t)) := by unfold blockVariance; ring
  rw [he, abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hr3 : r^3 ≤ √(t:ℝ) := (pow_le_pow_right₀ hr (by decide : 3 ≤ 5)).trans hr5
  calc
    _ ≤ a^2 * (C * √(t:ℝ) * r + C * √(t:ℝ) * r)*r^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ha.trans (add_le_add hn hu)) (sq_nonneg _)) (sq_nonneg _)
    _ = 2*a^2*C*√(t:ℝ)*r^3 := by ring
    _ ≤ 2*a^2*C*√(t:ℝ)*√(t:ℝ) := mul_le_mul_of_nonneg_left hr3 (by positivity)
    _ = _ := by rw [mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg _)]

def roughRate (t : ℕ) := √(log (log (log (t:ℝ))))

def roughThreshold (N : ℕ → ℕ) (I θ d : ℝ) (u t : ℕ) :=
  d*u - I*((N t : ℝ)-θ*t)

/-- The deterministic test on late dates, allowing an arbitrary signed
    error of at most the two-thirds power of the reset time. -/
theorem rough_block_test (N : ℕ → ℕ) (hN : Monotone N) (hle : ∀ t, N t ≤ t)
    (u : ℕ → ℕ) (s : ℕ → Finset ℕ) (I d a : ℝ) {τ θ C K : ℝ}
    (hτ : 0 < τ) (hθ : 0 ≤ θ) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (e : ℕ → ℕ → ℝ)
    (ht : ∀ T : ℕ, ∀ᶠ i in atTop, ∀ t ∈ s i, T ≤ t)
    (hw : ∀ᶠ i in atTop, ∀ t ∈ s i,
      (∀ w ∈ s i, (t:ℝ) ≤ K*w) ∧
      (u i : ℝ) ≤ C*√(t:ℝ)*roughRate t ∧
      |(N t:ℝ) - θ*t| ≤ C*√(t:ℝ)*roughRate t ∧
      |e i t| ≤ (u i:ℝ)^(2/3:ℝ)) :
    (Summable fun i => blockChance N (u i-1) a τ (s i)
      (fun t => roughThreshold N I θ d (u i) t + e i t)) ↔
    Summable (fun i => gaussianCells (s i)
      (fun t => clockBarrier I (√(a^2*θ+τ^2)) θ (d*u i) t (N t))
      (fun t => log (t:ℝ))) := by
  let Q := a^2*θ+τ^2
  have hQ : 0 < Q := by unfold Q; positivity
  have hC₀ := zero_le_one.trans hC
  let D := max (max 1 ((1+|d|+|I|)*C/√Q)) (max (Q/τ^2) (2*a^2*C/Q))
  have hD : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hD₀ := zero_le_one.trans hD
  have h₁ : (1+|d|+|I|)*C ≤ D*√Q := (div_le_iff₀ (sqrt_pos.mpr hQ)).mp
    ((le_max_right _ _).trans (le_max_left _ _))
  have h₂ : Q ≤ D*τ^2 := (div_le_iff₀ (by positivity : 0 < τ^2)).mp
    ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : 2*a^2*C ≤ D*Q := (div_le_iff₀ hQ).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨M,hM,h⟩ := barrier_error hD
  obtain ⟨J,hJ⟩ := exists_int_ge M
  have hj : 0 ≤ J := by exact_mod_cast hM.trans hJ
  obtain ⟨T,hT⟩ := eventually_atTop.1 rough_rate_eventually
  have hw' : ∀ᶠ i in atTop, ∀ t ∈ s i, 0 < t ∧ ∀ w ∈ s i, (t:ℝ) ≤ K*w := by
    filter_upwards [ht 1,hw] with i hi hh
    exact fun t h' => ⟨hi t h',(hh t h').1⟩
  refine Iff.trans (block_cells_iff N (fun i => u i-1) a hN hle hτ hK s _ hw')
    (gaussian_cells_iff s _ _ _ _ hj (fun _ => log Q) ?_)
  filter_upwards [ht T,hw,hw'] with i hi hh hp
  intro t ht'
  have ht₀ : 0 < (t:ℝ) := by exact_mod_cast (hp t ht').1
  obtain ⟨_,hu,hn,he⟩ := hh t ht'
  let r := roughRate t
  have hr : 1 ≤ r ∧ r^5 ≤ √(t:ℝ) := hT t (hi t ht')
  have hr₀ := zero_le_one.trans hr.1
  let V := blockVariance N (u i-1) a τ t
  have hV : 0 < V := blockVariance_pos N _ _ _ hN hτ t (hp t ht').1
  let B := roughThreshold N I θ d (u i) t
  have hB : |B| ≤ D*√(Q*t)*r := by
    rw [Real.sqrt_mul hQ.le]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (u i) : 0 ≤ (u i:ℝ))]
    calc
      _ ≤ |d| *(C*√(t:ℝ)*r) + |I| *(C*√(t:ℝ)*r) :=
        add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
      _ = (|d|+|I|)*C*√(t:ℝ)*r := by ring
      _ ≤ D*√Q*√(t:ℝ)*r := by
        have hx : (|d|+|I|)*C ≤ D*√Q :=
          (mul_le_mul_of_nonneg_right (by linarith : |d|+|I| ≤ 1+|d|+|I|) hC₀).trans h₁
        gcongr
      _ = _ := by ring
  have he' : |e i t| *r ≤ D*√(Q*t) := by
    rw [Real.sqrt_mul hQ.le,← mul_assoc]
    have hx : C ≤ D*√Q := (le_mul_of_one_le_left hC₀
      (by linarith [abs_nonneg d,abs_nonneg I] : 1 ≤ 1+|d|+|I|)).trans h₁
    exact (mul_le_mul_of_nonneg_right he hr₀).trans
      ((rough_power_bound hC hr.1 hr.2 (Nat.cast_nonneg _) hu).trans
        (mul_le_mul_of_nonneg_right hx (sqrt_nonneg _)))
  have hv : Q*t ≤ D*V := (mul_le_mul_of_nonneg_right h₂ ht₀.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (block_variance_bounds N _ a τ hN hle t).1 hD₀)
  have hv' : |V-Q*t| *r^2 ≤ D*(Q*t) := (rough_variance N hle a τ θ hC₀ hr.1 hr.2
    ((Nat.cast_le.mpr (Nat.sub_le (u i) 1)).trans hu) hn).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₃ ht₀.le)
  have H := h B (e i t) V (Q*t) r hV (by positivity) hr.1 hB he' hv hv'
  dsimp only at H
  rw [Real.sqrt_mul hQ.le,Real.log_mul hQ.ne' ht₀.ne',
    add_comm (log Q),← sub_sub] at H
  exact ⟨H.1.trans hJ,H.2.1.trans hJ,H.2.2.trans hJ⟩

end Irregular
