import CellPairTail

open Real Finset
noncomputable section
namespace Irregular

private lemma quiet_level_card (S : Finset (ℤ × ℤ)) {h : ℤ} {a L : ℝ}
    (hh : 1 ≤ h) (hL : 0 ≤ L) (hl : ∀ c ∈ S, c.1 = h)
    (hc : ∀ c ∈ S, ∃ t : ℝ, a ≤ t ∧ t ≤ a+L ∧ c.2 = ⌊(h:ℝ)*t⌋) :
    (S.card : ℝ) ≤ 2 + h*L := by
  have hp : 0 ≤ (h:ℝ) := by exact_mod_cast (by omega : 0 ≤ h)
  let m := ⌊(h:ℝ)*a⌋
  let n := ⌊(h:ℝ)*(a+L)⌋
  have hm : m ≤ n := Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hp)
  have ha : S.card ≤ (Icc m n).card := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro c hs
      obtain ⟨t,ht,hu,he⟩ := hc c hs
      rw [he]
      exact mem_Icc.mpr ⟨Int.floor_mono (mul_le_mul_of_nonneg_left ht hp),
        Int.floor_mono (mul_le_mul_of_nonneg_left hu hp)⟩
    · intro c hs d hd he
      exact Prod.ext ((hl c hs).trans (hl d hd).symm) he
  have he : ((Icc m n).card : ℝ) = (n:ℝ)+1-m := by
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    rfl
  refine (Nat.cast_le.mpr ha).trans (he.le.trans ?_)
  unfold m n
  linarith [Int.floor_le ((h:ℝ)*(a+L)), Int.lt_floor_add_one ((h:ℝ)*a)]

private def quietFactor (n : ℕ) := ((n:ℝ)+1) * exp (-(n:ℝ)/2)

private lemma quietFactor_summable : Summable quietFactor := by
  have hr : exp (-1/2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖exp (-1/2)‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)])
  simp only [pow_one] at hs
  refine (hs.add (summable_geometric_of_lt_one (Real.exp_pos _).le hr)).congr ?_
  intro n
  unfold quietFactor
  rw [← Real.exp_nat_mul,show (n:ℝ)*(-1/2) = -(n:ℝ)/2 by ring]
  ring

private lemma quiet_min_level {H : ℤ} {z : ℝ} (hH : 1 ≤ H) (hz : √(H:ℝ) ≤ z) :
    H ≤ cellLevel z := by
  have hp : 0 ≤ (H:ℝ) := by exact_mod_cast (by omega : 0 ≤ H)
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hz.trans (le_max_left z 0)) 2
  rw [Real.sq_sqrt hp] at hs
  exact (Int.le_floor.mpr hs).trans (le_max_right _ _)

private lemma quiet_band (S : Finset (ℤ × ℤ)) {H : ℤ} {a L : ℝ} (n : ℕ)
    (hH : 1 ≤ H) (hL : 0 ≤ L) (hl : ∀ c ∈ S, c.1 = H + n)
    (hc : ∀ c ∈ S, ∃ t : ℝ, a ≤ t ∧ t ≤ a+L ∧ c.2 = ⌊(c.1:ℝ)*t⌋) :
    (∑ c ∈ S, normalTail (√(c.1:ℝ))) ≤
      quietFactor n * ((2+(H:ℝ)*L) * normalTail (√(H:ℝ))) := by
  have ht : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hp : 0 ≤ (H:ℝ) := by linarith
  have hh : 1 ≤ H + (n:ℤ) := by omega
  have hcard := quiet_level_card S (a := a) hh hL hl (fun c h => by
    rw [← hl c h]
    exact hc c h)
  rw [Int.cast_add, Int.cast_natCast] at hcard
  have hu : (S.card : ℝ) ≤ ((n:ℝ)+1) * (2+(H:ℝ)*L) := by
    linarith only [hcard,Nat.cast_nonneg (α := ℝ) n,
      mul_le_mul_of_nonneg_right ht (show 0 ≤ (n:ℝ) * L by positivity)]
  have hw := normalTail_sqrt_ratio hp (show (H:ℝ) ≤ H+(n:ℝ) by simp)
  rw [add_sub_cancel_left] at hw
  have he : (∑ c ∈ S, normalTail (√(c.1:ℝ))) =
      ∑ _c ∈ S, normalTail (√((H:ℝ)+n)) := by
    refine sum_congr rfl fun c h => ?_
    rw [hl c h,Int.cast_add,Int.cast_natCast]
  rw [he,sum_const,nsmul_eq_mul]
  refine (mul_le_mul hu hw (normalTail_nonneg _) (by positivity)).trans_eq ?_
  unfold quietFactor
  ring

/-- Uniform in the lower level, the position and width of the window,
and the number of tested dates. The additive constant in 2 + H L
also controls arbitrarily narrow windows. -/
theorem quiet_window_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (s : Finset ι) (z x : ι → ℝ) {a L : ℝ} {H : ℤ},
      0 ≤ L → 1 ≤ H → (∀ i ∈ s, √(H:ℝ) ≤ z i) →
      (∀ i ∈ s, a ≤ x i ∧ x i ≤ a+L) →
      gaussianCells s z x ≤ C * (2+(H:ℝ)*L) * normalTail (√(H:ℝ)) := by
  have hn (n : ℕ) : 0 ≤ quietFactor n := by unfold quietFactor; positivity
  refine ⟨(∑' n, quietFactor n) + 1,add_pos_of_nonneg_of_pos (tsum_nonneg hn) zero_lt_one,?_⟩
  intro ι s z x a L H hL hH hz hx
  let T := occupiedCells s z x
  let g := fun c : ℤ × ℤ => (c.1-H).toNat
  let w := fun c : ℤ × ℤ => normalTail (√(c.1:ℝ))
  let B := (2+(H:ℝ)*L) * normalTail (√(H:ℝ))
  have hp : 0 ≤ (H:ℝ) := by exact_mod_cast (by omega : 0 ≤ H)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (normalTail_nonneg _)
  have hs : ∀ c ∈ T, g c ∈ T.image g := fun c hc => mem_image_of_mem _ hc
  change (∑ c ∈ T, w c) ≤ _
  rw [← sum_fiberwise_of_maps_to hs w, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((quietFactor_summable.sum_le_tsum (T.image g) (fun n _ => hn n)).trans
      (le_add_of_nonneg_right zero_le_one)) hB)
  rw [sum_mul]
  refine sum_le_sum fun n _ => quiet_band (a := a) _ n hH hL ?_ ?_
  · intro c hc
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    have hh : H ≤ (oneCell (z i) (x i)).1 := quiet_min_level hH (hz i hi)
    unfold g at he
    omega
  · intro c hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hc).1
    exact ⟨x i,(hx i hi).1,(hx i hi).2,rfl⟩

theorem quiet_window {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (s : Finset ι) (z x : ι → ℝ) {a : ℝ} {H : ℤ},
      1 ≤ H → (∀ i ∈ s, √(H:ℝ) ≤ z i) →
      (∀ i ∈ s, a ≤ x i ∧ x i ≤ a+L) →
      gaussianCells s z x ≤ C * (H:ℝ) * normalTail (√(H:ℝ)) := by
  obtain ⟨C,hC,h⟩ := quiet_window_bound
  refine ⟨C*(2+L),by positivity,?_⟩
  intro ι s z x a H hH hz hx
  refine (h s z x hL hH hz hx).trans (mul_le_mul_of_nonneg_right ?_ (normalTail_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [show 1 ≤ (H:ℝ) by exact_mod_cast hH]) hC.le

end Irregular
