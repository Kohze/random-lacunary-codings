import ResetBlocks
import FilterCap

open Filter Real Finset
open scoped Topology
noncomputable section
namespace Irregular

private theorem short_scale (q : Resets) (S : ℕ → ℝ) {χ : ℝ}
    (hs : Tendsto (fun t : ℕ => S t/(t:ℝ)) atTop (𝓝 χ)) :
    ∀ᶠ k in atTop, ∀ t ∈ (blockWindow q k).times,
      (χ-q.δ)*(t:ℝ) + 2*(t:ℝ)^(1/3:ℝ) ≤ S t := by
  have hp := q.pos
  have hr : Tendsto (fun t : ℕ => (t:ℝ)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((hs.eventually
    (lt_mem_nhds (show χ-q.δ/2 < χ by linarith))).and (hr.eventually (eventually_ge_atTop (4/q.δ))))
  filter_upwards [eventually_ge_atTop n] with k hk t ht
  have hst : q.s k ≤ t := (mem_Icc.mp ht).1
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (block_bounds q k).1.trans_le hst
  obtain ⟨ha,hb⟩ := hn t (hk.trans ((q.mono.id_le k).trans hst))
  have hu := (lt_div_iff₀ ht').mp ha
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hb)
    (show 0 ≤ (t:ℝ)^(1/3:ℝ) by positivity)
  rw [mul_right_comm, ← Real.rpow_add ht', show (2/3:ℝ)+1/3 = 1 by norm_num, Real.rpow_one] at hm
  linarith only [hu,hm]

/-- At a short prefix the deterministic information budget cannot offset
    the growth of the scale, even after the reset allowance is included. -/
theorem short_prefix (q : Resets) (F S : ℕ → ℝ) {χ γ L : ℝ}
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hd : 4*q.δ*(1+χ+L) < χ-γ) (hx : γ < χ)
    (hf : ∀ i t : ℕ, i ≤ t → F t-F i ≤ L*((t:ℝ)-i))
    (hs : Tendsto (fun t : ℕ => S t/(t:ℝ)) atTop (𝓝 χ)) :
    ∀ᶠ k in atTop, ∀ t ∈ (blockWindow q k).times,
      ¬q.δ*(t:ℝ) ≤ (t:ℝ)+1-q.s k →
        γ*q.s k + (F t-F (q.s k-1)-S t) ≤ -2*(t:ℝ)^(1/3:ℝ) := by
  have hp := q.pos
  have hχ := hγ.trans hx.le
  have hcoef : γ + L*q.δ ≤ χ-q.δ := by
    linarith only [hd, hp, mul_nonneg hp.le hL, mul_nonneg hp.le hχ]
  filter_upwards [short_scale q S hs] with k hk t ht he
  have hst : q.s k ≤ t := (mem_Icc.mp ht).1
  have hst' : (q.s k:ℝ) ≤ t := by exact_mod_cast hst
  have hu := hf _ _ ((Nat.sub_le (q.s k) 1).trans hst)
  rw [Nat.cast_sub (block_bounds q k).1, Nat.cast_one] at hu
  linarith only [hk t ht, hu, mul_le_mul_of_nonneg_left hst' hγ,
    mul_le_mul_of_nonneg_left (le_of_not_ge he) hL,
    mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) t)]

/-- On a wholly short block the cost uses the *next* reset precision.
    Control it by γ(n+1) and use t ≥ (1−δ)n throughout the block. -/
theorem short_block_zero (q : Resets) (F S : ℕ → ℝ) {χ γ L : ℝ}
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hd : 4*q.δ*(1+χ+L) < χ-γ) (hx : γ < χ)
    (hf : ∀ i t : ℕ, i ≤ t → F t-F i ≤ L*((t:ℝ)-i))
    (hs : Tendsto (fun t : ℕ => S t/(t:ℝ)) atTop (𝓝 χ))
    (hg : ∀ j : ℕ, q.g j ≤ γ*j) :
    ∀ᶠ k in atTop, ¬q.δ*(lastDate q k:ℝ) ≤ (lastDate q k:ℝ)+1-q.s k →
      roundedGain (blockWindow q k) (fun t => F t-F (q.s k-1)) S
        (q.g (lastDate q k+1)) = 0 := by
  have hp := q.pos
  have hχ := hγ.trans hx.le
  have hpos : 0 ≤ χ-q.δ := by
    linarith only [hd,hγ,hp,mul_nonneg hp.le hL,mul_nonneg hp.le hχ]
  have hcoef : L*q.δ + γ*(1+q.δ) ≤ (χ-q.δ)*(1-q.δ) := by
    linarith only [hd,hp,mul_nonneg hp.le hL,mul_nonneg hp.le hχ,
      mul_le_mul_of_nonneg_left hx.le hp.le,sq_nonneg q.δ]
  filter_upwards [short_scale q S hs] with k hk he
  let G := q.g (lastDate q k+1)
  let f := fun t => net (F t-F (q.s k-1)) (S t) G
  obtain ⟨t,ht,htop⟩ := peak_witness (blockWindow q k) f
  obtain ⟨ha,hb⟩ := mem_Icc.mp ht
  have ha' : (q.s k:ℝ) ≤ t := by exact_mod_cast ha
  have hb' : (t:ℝ) ≤ lastDate q k := by exact_mod_cast hb
  have hm := le_of_not_ge he
  have hlow : (1-q.δ)*(lastDate q k:ℝ) ≤ t := by linarith
  have hlen : (t:ℝ) - (q.s k-1:ℕ) ≤ q.δ*(lastDate q k:ℝ) := by
    rw [Nat.cast_sub (block_bounds q k).1, Nat.cast_one]
    linarith
  have hcost : G ≤ γ*((1+q.δ)*(lastDate q k:ℝ)) := by
    refine (hg _).trans (mul_le_mul_of_nonneg_left ?_ hγ)
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hnet : f t ≤ 0 := by
    unfold f
    rw [net_eq_min]
    apply min_le_of_right_le
    have hf' := (hf _ _ ((Nat.sub_le (q.s k) 1).trans ha)).trans (mul_le_mul_of_nonneg_left hlen hL)
    have hpow : 0 ≤ (t:ℝ)^(1/3:ℝ) := by positivity
    linarith only [hf',hk t ht,hpow,hcost,mul_le_mul_of_nonneg_left hlow hpos,
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) (lastDate q k))]
  have hceil : ⌈peak (blockWindow q k) f⌉ ≤ (0:ℤ) :=
    Int.ceil_le.mpr (by rw [Int.cast_zero,htop]; exact hnet)
  change ((max ⌈peak (blockWindow q k) f⌉ 0 : ℤ) : ℝ) = 0
  rw [max_eq_right hceil, Int.cast_zero]

end Irregular
