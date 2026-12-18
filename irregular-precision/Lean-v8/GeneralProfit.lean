import GeneralEvent
import GeneralGrowth
import GeneralHistoryRates

open Real Filter Finset MeasureTheory
noncomputable section
namespace Irregular

def profitBudget (I a χ τ γ C D : ℝ) := I*C+2*a+τ+γ*D+I*D+χ

theorem general_history_bound (q : Resets) (O : Set ℕ) {I a χ τ γ θ C D R : ℝ}
    (hi : 0 < I) (ha : 0 ≤ a) (hg : 0 < γ) (hd : γ < χ) (ht : 0 < τ)
    (hθ : I*θ = χ) (hc : 1 ≤ C) (hD : 0 ≤ D) (hR : 1 ≤ R)
    (hg' : ∀ j, q.g j = γ*j)
    (x : ℕ → ℝ) (j : ℕ) (hj : j ∈ longBlocks q (j+1))
    (hs : (q.s j:ℝ) ≤ D*R)
    (hn : ∀ t : ℕ, t ≤ q.s (j+1) → |(observationCount O t:ℝ)-θ*t| ≤ C*R)
    (hw : ∀ t : ℕ, t ≤ q.s (j+1) → |streamWalk 1 x t| ≤ R)
    (hb : ∀ t : ℕ, t ≤ q.s (j+1) → |streamWalk 0 x t| ≤ R) :
    |generalShift q (observationCount O) I a χ τ (χ-γ) x (j+1)| ≤
      (((j+1:ℕ):ℝ)+1)*profitBudget I a χ τ γ C D*R := by
  let N := observationCount O
  let n := lastDate q j
  let S : ℝ := q.s (j+1)
  have he : n+1 = q.s (j+1) := Nat.sub_add_cancel (block_bounds q (j+1)).1
  have hnS : (n:ℝ)+1 = S := by unfold S; exact_mod_cast he
  have hn' : n ≤ q.s (j+1) := by omega
  have hS : 0 ≤ S := by unfold S; positivity
  have hx := hg.trans hd
  have hC := zero_le_one.trans hc
  have hR' := zero_le_one.trans hR
  let P := generalProfit q N I a χ τ x
  let B := profitBudget I a χ τ γ C D
  have hB : 0 ≤ B := by unfold B profitBudget; positivity
  have hnon : ∀ k, 0 ≤ P k := fun _ => profit_nonneg _ _ _ _
  have hcount (t : ℕ) (hle : t ≤ q.s (j+1)) :
      -(I*C*R) ≤ I*N t-χ*t ∧ I*N t-χ*t ≤ I*C*R := by
    have h := abs_le.mp (hn t hle)
    unfold N
    rw [← hθ]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h.1 hi.le]
    linarith only [mul_le_mul_of_nonneg_left h.2 hi.le]
  have hwalk (t : ℕ) (hle : t ≤ q.s (j+1)) :
      -(a*R) ≤ a*streamWalk 0 x (N t) ∧ a*streamWalk 0 x (N t) ≤ a*R := by
    have h := abs_le.mp (hb _ ((observationCount_le O _).trans hle))
    exact ⟨by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left h.1 ha,
      mul_le_mul_of_nonneg_left h.2 ha⟩
  have hM (k : ℕ) (hk : k ≤ j) :
      P k ≤ γ*(q.s (k+1):ℝ) + (I*C+2*a+τ)*R := by
    apply profit_le _ _ _ _ _ (by positivity)
    intro t ht'
    have hend : lastDate q k+1 = q.s (k+1) := Nat.sub_add_cancel (block_bounds q _).1
    have hsk : q.s (k+1) ≤ q.s (j+1) := q.mono.monotone (Nat.succ_le_succ hk)
    have hu : t ≤ q.s (j+1) := by have := (mem_Icc.mp ht').2; omega
    have hv := (Nat.sub_le (q.s k) 1).trans (q.mono.monotone (Nat.le_succ_of_le hk))
    rw [net_eq_min,hg',hend]
    apply min_le_of_right_le
    unfold observed
    have hp : 0 ≤ I*N (q.s k-1) := by positivity
    linarith only [hp,(hcount t hu).2,(hwalk t hu).2,(hwalk _ hv).1,
      mul_le_mul_of_nonneg_left (abs_le.mp (hw t hu)).1 ht.le]
  have hlarge : (I*C+2*a+τ)*R + γ*(D*R) ≤ B*R := by
    unfold B profitBudget
    linarith only [mul_nonneg (mul_nonneg hi.le hD) hR',mul_nonneg hx.le hR']
  have htotal : ∑ k ∈ longBlocks q (j+1), P k ≤ γ*S + ((j:ℝ)+1)*B*R := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => hnon k)).trans ?_
    rw [sum_range_succ]
    have hh : ∑ k ∈ range j, P k ≤ ∑ _k ∈ range j, B*R := by
      refine sum_le_sum fun k hk => (hM k (mem_range.mp hk).le).trans ?_
      have hk' : (q.s (k+1):ℝ) ≤ D*R :=
        (Nat.cast_le.mpr (q.mono.monotone (mem_range.mp hk))).trans hs
      linarith only [hlarge,mul_le_mul_of_nonneg_left hk' hg.le]
    rw [sum_const,card_range,nsmul_eq_mul] at hh
    unfold S
    linarith only [hh,hM j le_rfl,hlarge,mul_nonneg hg.le (mul_nonneg hD hR')]
  have hbase := Finset.single_le_sum (f := P) (fun k _ => hnon k) hj
  have hlow : I*N n-I*(D*R)-2*a*R-((χ-γ)*S+τ*R) ≤ P j := by
    have hm : n ∈ (blockWindow q j).times := mem_Icc.mpr ⟨(block_bounds q j).2,le_rfl⟩
    apply le_trans _ (net_le_profit _ _ _ _ hm)
    unfold net observed
    rw [hg',show lastDate q j+1 = q.s (j+1) from he]
    apply sub_le_sub
    · have hcnt : (N (q.s j-1):ℝ) ≤ D*R :=
        (Nat.cast_le.mpr ((observationCount_le O _).trans (Nat.sub_le _ _))).trans hs
      have hv := (Nat.sub_le (q.s j) 1).trans (q.mono.monotone (Nat.le_succ j))
      linarith only [mul_le_mul_of_nonneg_left hcnt hi.le,(hwalk n hn').1,(hwalk _ hv).2]
    apply max_le
    · change χ*(n:ℝ)+τ*streamWalk 1 x n-γ*S ≤ _
      linarith only [congrArg (χ * ·) hnS,hx,mul_le_mul_of_nonneg_left (abs_le.mp (hw n hn')).2 ht.le]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd.le) hS) (mul_nonneg ht.le hR')
  change |(∑ k ∈ longBlocks q (j+1), P k) + (χ-γ)*S - I*N n| ≤ _
  rw [Nat.cast_add,Nat.cast_one,abs_le]
  have h₁ : (I*D+2*a+τ)*R ≤ B*R := by
    apply mul_le_mul_of_nonneg_right _ hR'
    unfold B profitBudget
    linarith only [mul_nonneg hi.le hC,mul_nonneg hg.le hD,hx]
  have h₂ : I*C*R+χ ≤ B*R := by
    unfold B profitBudget
    linarith only [mul_nonneg ha hR',mul_nonneg ht.le hR',mul_nonneg (mul_nonneg hg.le hD) hR',
      mul_nonneg (mul_nonneg hi.le hD) hR',mul_le_mul_of_nonneg_left hR hx.le]
  constructor
  · linarith only [hlow,hbase,h₁,show 0 ≤ ((j:ℝ)+1)*B*R by positivity]
  linarith only [htotal,h₂,congrArg (χ * ·) hnS,(hcount n hn').1]

def pastNoise (q : Resets) (z i : ℕ) := {x | ∃ t : ℕ, t ≤ q.s i ∧
      (q.s i:ℝ)^(3/5:ℝ) < |streamWalk z x t|}

def pastBad (q : Resets) (i : ℕ) := pastNoise q 0 i ∪ pastNoise q 1 i

theorem past_bad_summable (q : Resets) :
    Summable fun i => canonicalWalk.real (pastBad q i) := by
  have h (z : ℕ) : Summable fun i => canonicalWalk.real (pastNoise q z i) :=
    (walk_history_noise z).comp_injective q.mono.injective
  exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
    (fun i => measureReal_union_le (pastNoise q 0 i) (pastNoise q 1 i)) ((h 0).add (h 1))

theorem general_past (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c)
    (O : Set ℕ) {I a χ τ γ θ C : ℝ}
    (hi : 0 < I) (ha : 0 ≤ a) (hg : 0 < γ) (hd : γ < χ) (ht : 0 < τ)
    (hθ : I*θ = χ) (hC : 1 ≤ C) (hg' : ∀ j, q.g j = γ*j)
    (ho : ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-θ*t| ≤ C*√(t:ℝ)*roughRate t) :
    ∀ᶠ i in atTop, ∀ x, x ∉ pastBad q i →
    |generalShift q (observationCount O) I a χ τ (χ-γ) x i| ≤ (q.s i:ℝ)^(2/3:ℝ) := by
  have hdy := (general_growth q hc hr).mono fun _ h => h.1
  obtain ⟨m,hm⟩ := eventually_atTop.mp (general_start q hc hr)
  filter_upwards [eventually_ge_atTop (m+1),general_counts q O hC ho,
    general_absorb q hdy (profitBudget I a χ τ γ C (2/√c))] with i he hn hu x hx
  apply le_trans _ hu
  cases i with
  | zero => omega
  | succ j =>
    obtain ⟨hj,hs⟩ := hm j (by omega)
    refine general_history_bound q O hi ha hg hd ht hθ hC (by positivity)
      (Real.one_le_rpow (by exact_mod_cast ((block_bounds q (j+1)).1 : 1 ≤ q.s (j+1)))
        (by norm_num)) hg' x j hj hs hn ?_ ?_
    · exact fun t ht' => le_of_not_gt fun hh => hx (Or.inr ⟨t,ht',hh⟩)
    exact fun t ht' => le_of_not_gt fun hh => hx (Or.inl ⟨t,ht',hh⟩)

end Irregular
