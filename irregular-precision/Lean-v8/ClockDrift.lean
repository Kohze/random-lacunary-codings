import Clocks
import ScoreSlope

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

/-- Dyadic endpoint geometry. Only completed blocks need be geometrically separated. -/
structure DyadicProfile (P : Calendar) (l : ℕ) (n : ℕ → ℝ) (r : ℝ) : Prop where
  sep : ∀ i ∈ P.test.K, ∀ k ∈ P.test.K, i < k → √(n i) ≤ r * √(n k)
  upper : ∀ k ∈ P.test.K, n k ≤ 2 * (2:ℝ)^l
  prior : ∀ k ∈ P.test.K, ∀ t ∈ insert (P.prev k) (P.test.W k).times, (t:ℝ) ≤ n k
  terminal : ∀ t ∈ insert P.start P.test.J.times, (t:ℝ) ≤ 2 * (2:ℝ)^l

/-- The contribution from all dates below the square root of the dyadic scale. -/
theorem clock_small_cost :
    ∀ᶠ l : ℕ in atTop,
      ((l:ℝ)+1) * √(√((2:ℝ)^l)) * √(log (l:ℝ)) ≤ √((2:ℝ)^l) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 8 (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num)),
    eventually_ge_atTop 1] with l h hl
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hlog : √(log (l:ℝ)) ≤ (l:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < l by linarith)]⟩
  have hlt : (l:ℝ)^8 < 1/16 * (2:ℝ)^l :=
    (div_lt_iff₀ (by positivity : (0:ℝ) < 2^l)).mp h
  have hroot : 2 * (l:ℝ)^2 ≤ √(√((2:ℝ)^l)) := by
    rw [Real.le_sqrt (by positivity) (by positivity), Real.le_sqrt (by positivity) (by positivity)]
    convert (show 16 * (l:ℝ)^8 ≤ 2^l by linarith) using 1
    ring
  have hc : ((l:ℝ)+1) * √(log (l:ℝ)) ≤ √(√((2:ℝ)^l)) :=
    (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (l:ℝ) + 1)).trans
      ((show ((l:ℝ)+1) * (l:ℝ) ≤ 2 * (l:ℝ)^2 by nlinarith).trans hroot)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ √(√((2:ℝ)^l)))).trans_eq
    (Real.mul_self_sqrt (by positivity))

/-- A uniform dyadic majorant, valid even for clock dates in the exceptional finite prefix. -/
theorem clock_uniform_drift (N M : ℕ → ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hclock : ∀ᶠ t : ℕ in atTop,
      |(N t : ℝ) - M t| ≤ D * √(t:ℝ) / √(log (log (t:ℝ)))) :
    ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, ∀ u : ℝ, (t:ℝ) ≤ u →
      |(N t : ℝ) - M t| * √(log (l:ℝ)) ≤
      2 * D * √u + (D+1) * √(√((2:ℝ)^l)) * √(log (l:ℝ)) := by
  have hlog : Tendsto (fun t : ℕ => log (t:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (hclock.and ((Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop 1)))
  obtain ⟨k, _, hk⟩ := exists_max_image (range (m+1))
    (fun t => |(N t : ℝ) - M t|) (by simp)
  have hr : Tendsto (fun l : ℕ => √(√((2:ℝ)^l))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  filter_upwards [hr.eventually (eventually_ge_atTop |(N k : ℝ) - M k|),
    hlog.eventually (eventually_ge_atTop (-2 * log (log 2 / 2))),
    eventually_ge_atTop 1] with l hmax hl hl' t u htu
  have hsmall (h : |(N t : ℝ) - M t| ≤ (D+1) * √(√((2:ℝ)^l))) :
      |(N t : ℝ) - M t| * √(log (l:ℝ)) ≤
        2 * D * √u + (D+1) * √(√((2:ℝ)^l)) * √(log (l:ℝ)) :=
    (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  by_cases hmt : m ≤ t
  · obtain ⟨hδ, hh⟩ := hm t hmt
    change 1 ≤ log (log (t:ℝ)) at hh
    have hp : (0:ℝ) < √(log (log (t:ℝ))) := Real.sqrt_pos.2 (by linarith)
    have hδ' := (le_div_iff₀ hp).mp hδ
    by_cases hs : (t:ℝ) ≤ √((2:ℝ)^l)
    · apply hsmall
      have hone : (1:ℝ) ≤ √(log (log (t:ℝ))) :=
        (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      exact (le_mul_of_one_le_right (abs_nonneg _) hone).trans
        (hδ'.trans (mul_le_mul (by linarith) (Real.sqrt_le_sqrt hs) (by positivity) (by positivity)))
    have ht : (0:ℝ) < t := lt_of_le_of_lt (by positivity) (lt_of_not_ge hs)
    have hpow : (2:ℝ)^l ≤ (t:ℝ)^2 :=
      (Real.sqrt_le_iff.mp (le_of_not_ge hs)).2
    have hlogs := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlogs
    norm_num at hlogs
    have hlpos : (0:ℝ) < l := by exact_mod_cast hl'
    have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hlogs' := Real.log_le_log (by positivity : 0 < (l:ℝ) * (log 2 / 2))
      (show (l:ℝ) * (log 2 / 2) ≤ log (t:ℝ) by linarith)
    rw [Real.log_mul (by positivity) (by positivity)] at hlogs'
    have hratio : √(log (l:ℝ)) ≤ 2 * √(log (log (t:ℝ))) := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      exact ⟨by positivity, by linarith⟩
    apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ ≤ |(N t : ℝ) - M t| * (2 * √(log (log (t:ℝ)))) :=
        mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
      _ = 2 * (|(N t : ℝ) - M t| * √(log (log (t:ℝ)))) := by ring
      _ ≤ 2 * (D * √u) := mul_le_mul_of_nonneg_left
        (hδ'.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htu) hD)) (by norm_num)
      _ = _ := by ring
  · apply hsmall
    exact ((hk t (mem_range.mpr (by omega))).trans hmax).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))

/-- Sum a scaled endpoint estimate, charging its uniform remainder per block
    and summing its square-root part geometrically. -/
theorem DyadicProfile.scaled_charge {P : Calendar} {l : ℕ} {n : ℕ → ℝ} {r : ℝ}
    (hp : DyadicProfile P l n r) (hr : 0 ≤ r) (hr' : r < 1)
    (d : ℕ → ℝ) {H R S : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ t : ℕ, ∀ u : ℝ, (t:ℝ) ≤ u → d t * S ≤ H * √u + R) :
    charge P d * S ≤ (2*H)*(2/(1-r)+2) * √((2:ℝ)^l) +
      ((P.test.K.card:ℝ)+1) * (2*R) := by
  have hroot : √(2 * (2:ℝ)^l) ≤ 2 * √((2:ℝ)^l) := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
  have hsum := geometric_profile_bound P.test.K (fun k => √(n k)) hr hr'
    (by positivity : 0 ≤ 2 * √((2:ℝ)^l)) hp.sep
    (fun k hk => (Real.sqrt_le_sqrt (hp.upper k hk)).trans hroot)
  have hpair (W : Window) (p : ℕ) (u : ℝ)
      (hu : ∀ t ∈ insert p W.times, (t:ℝ) ≤ u) :
      (peak W d + d p) * S ≤ 2*H * √u + 2*R := by
    obtain ⟨t, ht, he⟩ := peak_witness W d
    rw [he, add_mul]
    linarith [hbound t u (hu t (mem_insert_of_mem ht)),
      hbound p u (hu p (mem_insert_self _ _))]
  have hb := Finset.sum_le_sum (s := P.test.K)
    (fun k hk => hpair (P.test.W k) (P.prev k) (n k) (hp.prior k hk))
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hb
  have hj := hpair P.test.J P.start (2 * (2:ℝ)^l) hp.terminal
  unfold charge
  rw [add_mul, Finset.sum_mul]
  apply (add_le_add hb hj).trans
  calc
    _ ≤ (2*H * (2 * √((2:ℝ)^l) / (1-r)) + (P.test.K.card:ℝ) * (2*R)) +
        (2*H * (2 * √((2:ℝ)^l)) + 2*R) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) le_rfl)
        (add_le_add (mul_le_mul_of_nonneg_left hroot (by positivity)) le_rfl)
    _ = _ := by ring

/-- Verify the deterministic cost hypothesis of `clock_series_comparison` from
    asymptotic count drift, geometric endpoint growth, a linear block-count
    bound, and the dyadic tolerance and scale estimates. -/
theorem dyadic_clock_charge (P : ℕ → Calendar) (epoch : ℕ → ℕ) (het : Tendsto epoch atTop atTop) (N M : ℕ → ℕ) (σ b : ℕ → ℝ)
    {I a D L c K : ℝ} (hi : 0 ≤ I) (ha : 0 ≤ a) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hc : 0 < c) (hK : 0 ≤ K)
    (hclock : ∀ᶠ t : ℕ in atTop,
      |(N t : ℝ) - M t| ≤ D * √(t:ℝ) / √(log (log (t:ℝ))))
    (hσ : ∀ᶠ l : ℕ in atTop, c * √((2:ℝ)^(epoch l)) ≤ σ l)
    (hb : ∀ᶠ l : ℕ in atTop, ((epoch l:ℝ)+1)*b l ≤ L * √((2:ℝ)^(epoch l)) / √(log (epoch l:ℝ)))
    (hb0 : ∀ l, 0 ≤ b l)
    (hcard : ∀ᶠ l : ℕ in atTop, (((P l).test.K.card:ℝ)+1) ≤ K*((epoch l:ℝ)+1))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ → ℕ → ℝ)
    (hgeom : ∀ᶠ l : ℕ in atTop, DyadicProfile (P l) (epoch l) (n l) r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l : ℕ in atTop,
      charge (P l) (deviation N M I a (b l)) ≤ C / √(log (epoch l:ℝ)) * σ l := by
  let H := I * (2*D)
  let A := 2*H * (2/(1-r)+2)
  let G := 2*K * (I*(D+1) + a*L)
  have hH : 0 ≤ H := by unfold H; positivity
  have hA : 0 ≤ A := by
    have hpos := sub_pos.mpr hr'
    unfold A
    positivity
  have hG : 0 ≤ G := by unfold G; positivity
  refine ⟨(A + G)/c, by positivity, ?_⟩
  filter_upwards [hσ, hb, hcard, hgeom, het.eventually (clock_uniform_drift N M hD hclock),
    het.eventually clock_small_cost, het.eventually (eventually_gt_atTop 1)] with l hs ht hk hg hd hw hl
  let T := √((2:ℝ)^(epoch l))
  let S := √(log (epoch l:ℝ))
  let R := I * (D+1) * √T * S + a * b l * S
  have hS : 0 < S := Real.sqrt_pos.2 (Real.log_pos (by exact_mod_cast hl))
  have hR : 0 ≤ R := by
    have hbl := hb0 l
    unfold R
    positivity
  have hbound (t : ℕ) (u : ℝ) (htu : (t:ℝ) ≤ u) :
      deviation N M I a (b l) t * S ≤ H * √u + R := by
    unfold deviation H R T S
    linarith only [mul_le_mul_of_nonneg_left (hd t u htu) hi]
  have hcost := hg.scaled_charge hr hr' _ hH hbound
  have hrem : (((P l).test.K.card:ℝ)+1) * (2*R) ≤ G * T := by
    apply (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2*R)).trans
    have ht' := (le_div_iff₀ hS).mp ht
    calc
      _ = 2*K * (I*(D+1) * (((epoch l:ℝ)+1) * √T * S) + a * (((epoch l:ℝ)+1) * b l * S)) := by
        unfold R
        ring
      _ ≤ 2*K * (I*(D+1) * T + a * (L * T)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
            (mul_le_mul_of_nonneg_left ht' ha)) (by positivity)
      _ = G * T := by unfold G; ring
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hS).mpr
  calc
    _ ≤ A * T + G * T := hcost.trans (add_le_add le_rfl hrem)
    _ = (A+G)/c * (c*T) := by rw [← add_mul, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

end Irregular
