import RecoveryApplication
import BlockCells
import BrownianPair
import Drawdown
import DriftControl
import HistoryNoise
import HistoryRates
import LongBudget
import MarginCost
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


theorem slope_tail {Y : (ℕ → ℝ) → ℝ} {v : NNReal} {c D r : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hlaw : HasLaw Y (gaussianReal 0 v) canonicalWalk)
    (hv : (v : ℝ) ≤ D * r) (i : ℕ) :
    canonicalWalk.real {ω | c*r + D/c * log (2+i:ℝ) ≤ Y ω} ≤
      1 / (2+i:ℝ)^2 := by
  have hi : Integrable (fun ω => exp (2*c/D * Y ω)) canonicalWalk := by
    rw [← mgf_pos_iff, mgf_gaussianReal hlaw]
    exact exp_pos _
  have h := measure_ge_le_exp_cgf (c*r + D/c * log (2+i:ℝ)) (show 0 ≤ 2*c/D by positivity) hi
  rw [cgf_gaussianReal hlaw, zero_mul, zero_add] at h
  rw [show 1/(2+i:ℝ)^2 = exp (-2 * log (2+i:ℝ)) by
    rw [neg_mul,exp_neg,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log (by positivity)]
    norm_num]
  refine h.trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ -(2*c/D)*(c*r + D/c * log (2+i:ℝ)) + D*r*(2*c/D)^2/2 := by gcongr
    _ = _ := by field_simp; ring

theorem upper_increments (z : ℕ) (a : ℝ) {c : ℝ} (hc : 0 < c)
    (n : ℕ → ℕ) (hn : ∀ i, i ≤ n i) :
    ∀ᵐ x ∂canonicalWalk, ∀ᶠ i : ℕ in atTop,
      a*(streamWalk z x (n i)-streamWalk z x i) ≤
      c*((n i:ℝ)-i)+(a^2+1)/c*log (2+i:ℝ) := by
  let Y := fun i (x : ℕ → ℝ) => a*(streamWalk z x (n i)-streamWalk z x i)
  let E := fun i => {x | c*((n i:ℝ)-i)+(a^2+1)/c*log (2+i:ℝ) ≤ Y i x}
  have hs : Summable (fun i => canonicalWalk.real (E i)) := by
    have ht := (summable_nat_add_iff 2).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide))
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun i => ?_) ht
    have hl := gaussianReal_const_mul (streamWalk_increment_law canonical_measurable
      canonical_independent canonical_law z i (n i) (hn i)) a
    rw [mul_zero] at hl
    simp only [Nat.cast_add,Nat.cast_ofNat,add_comm (i:ℝ) 2]
    refine slope_tail hc (by positivity : 0 < a^2+1) hl ?_ i
    rw [NNReal.coe_mul,NNReal.coe_natCast,Nat.cast_sub (hn i)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (sub_nonneg.mpr (Nat.cast_le.mpr (hn i)))
  have hh := hs.tsum_ofReal_ne_top
  simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  filter_upwards [ae_eventually_notMem hh] with x hx
  filter_upwards [hx] with i hi
  exact le_of_not_ge hi

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


def containingEnd (q : Resets) (t : ℕ) :=
  if h : ∃ k, t ∈ (blockWindow q k).times then lastDate q h.choose else t

theorem end_ge (q : Resets) (t : ℕ) : t ≤ containingEnd q t := by
  unfold containingEnd
  split
  next h => exact (mem_Icc.mp h.choose_spec).2
  exact le_rfl

theorem end_eq (q : Resets) (k : ℕ) {t : ℕ} (ht : t ∈ (blockWindow q k).times) :
    containingEnd q t = lastDate q k := by
  have h : ∃ i, t ∈ (blockWindow q i).times := ⟨k,ht⟩
  rw [containingEnd,dite_eq_left h]
  congr 1
  have hp := mem_Icc.mp h.choose_spec
  have hk := mem_Icc.mp ht
  exact le_antisymm (le_of_not_gt fun e => (block_order q e).not_ge (hp.1.trans hk.2))
    (le_of_not_gt fun e => (block_order q e).not_ge (hk.1.trans hp.2))

def info (I a : ℝ) (x : ℕ → ℝ) (t : ℕ) := I * t + a * streamWalk 0 x t
def scale (χ τ : ℝ) (x : ℕ → ℝ) (t : ℕ) := χ * t + τ * streamWalk 1 x t

def Rising (q : Resets) (A S : ℕ → ℝ) (C D : ℝ) :=
  ∀ k, ∀ t ∈ (blockWindow q k).times,
    A t - S t ≤ A (lastDate q k) - S (lastDate q k) + C + D*log (2+(t:ℝ))

theorem rising (q : Resets) (a τ : ℝ) {I χ : ℝ} (h : χ < I) :
    ∀ᵐ x ∂canonicalWalk, ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ Rising q (info I a x) (scale χ τ x) C D := by
  let c := (I-χ)/2
  have hc : 0 < c := half_pos (sub_pos.mpr h)
  let n := containingEnd q
  let D := ((-a)^2+1)/c+(τ^2+1)/c
  filter_upwards [upper_increments 0 (-a) hc n (end_ge q),
    upper_increments 1 τ hc n (end_ge q)] with x hx hy
  let f := fun t => info I a x t - scale χ τ x t -
    (info I a x (n t) - scale χ τ x (n t)) - D*log (2+(t:ℝ))
  have h' : ∀ᶠ t in atTop, f t ≤ 0 := by
    filter_upwards [hx,hy] with t ht hu
    unfold f info scale D
    rw [add_mul]
    have hv : 2*c = I-χ := by unfold c;ring
    linarith [congrArg (fun r => r*((n t:ℝ)-t)) hv]
  obtain ⟨m,hm⟩ := eventually_atTop.mp h'
  obtain ⟨j,_,hj⟩ := exists_max_image (range (m+1)) f (by simp)
  refine ⟨|f j|,D,abs_nonneg _,by unfold D;positivity,?_⟩
  intro k t ht
  have h₁ : f t ≤ |f j| := by
    by_cases hs : m ≤ t
    · exact (hm t hs).trans (abs_nonneg _)
    exact (hj t (mem_range.mpr (by omega))).trans (le_abs_self _)
  have he : n t = lastDate q k := end_eq q k ht
  change info I a x t - scale χ τ x t -
    (info I a x (n t) - scale χ τ x (n t)) - D*log (2+(t:ℝ)) ≤ _ at h₁
  rw [he] at h₁
  linarith

def point (q : Resets) (A S : ℕ → ℝ) (k : ℕ) :=
  (A (lastDate q k) - A (q.s k-1)) - S (lastDate q k)

def saved (q : Resets) (A S : ℕ → ℝ) (k : ℕ) :=
  max (q.g (lastDate q k+1) + point q A S k) 0

def terminal (q : Resets) (A S : ℕ → ℝ) (k : ℕ) :=
  (∑ j ∈ longBlocks q k, saved q A S j) + point q A S k

def Long (q : Resets) (k : ℕ) :=
  q.δ * (lastDate q k : ℝ) ≤ (lastDate q k : ℝ) + 1 - (q.s k : ℝ)

def endMass (q : Resets) (I v χ τ : ℝ) (k : ℕ) :=
  if Long q k then canonicalWalk.real {x | 0 < terminal q (info I (√v) x) (scale χ τ x) k} else 0

theorem rent (q : Resets) {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) :
    ∀ᶠ u : Eligible q in cofinite, ∀ t ∈ eligibleTimes q u.val,
      ((longBlocks q u.val.2).card+1:ℝ)*(C+D*log (2+(t:ℝ))) ≤ 2*resetBuffer q u := by
  let K := 2/q.δ
  have hn : 0 ≤ K := div_nonneg zero_le_two q.pos.le
  obtain ⟨m,hm⟩ := eventually_atTop.mp (prefix_cost (mul_nonneg hn hd)
    (add_nonneg (mul_nonneg hn hc) hd))
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn'⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop C))
  filter_upwards [eligible_times_late q m,eligible_times_late q n] with u hu hv t h
  have hst : (q.s u.val.2:ℝ) ≤ t := Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp h).1).1
  have hb : ((longBlocks q u.val.2).card:ℝ) ≤ K*log (2+(t:ℝ)) :=
    (long_card_log q _).trans (mul_le_mul_of_nonneg_left (log_le_log
      (by positivity) (add_le_add_right hst _)) hn)
  have hl : 0 ≤ log (2+(t:ℝ)) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) t])
  apply le_trans _ (physical_buffer q u h)
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add_left hb 1)
    (show 0 ≤ C+D*log (2+(t:ℝ)) by positivity))
  linarith [hm t (hu t h),hn' t (hv t h)]
end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


def raw (q : Resets) (A S : ℕ → ℝ) (u : Eligible q) :=
  (∑ j ∈ longBlocks q u.val.2, profit (blockWindow q j) (fun t => A t - A (q.s j-1))
    S (q.g (lastDate q j+1))) +
  peak (exactCalendar q u).test.J (fun t => A t - A (q.s u.val.2-1) - S t)

theorem raw_eq (q : Resets) (I v χ τ : ℝ) (x : ℕ → ℝ) (u : Eligible q) :
    randomScore q Set.univ I v χ τ x u =
      raw q (info I (√v) x) (scale χ τ x) u := by
  have he : observationCount Set.univ = id := by
    ext t
    simp [observationCount,Nat.card_Icc]
  rw [randomScore,he]
  rfl

theorem dominates (q : Resets) (A S : ℕ → ℝ)
    {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : Rising q A S C D) :
    ∀ᶠ u : Eligible q in cofinite,
      raw q A S u ≤ terminal q A S u.val.2 + 2*resetBuffer q u := by
  filter_upwards [rent q hc hd] with u hu
  let k := u.val.2
  let J := (exactCalendar q u).test.J
  obtain ⟨t,ht,hp⟩ := peak_witness J (fun t => A t - A (q.s k-1) - S t)
  let c := C+D*log (2+(t:ℝ))
  have hl : 0 ≤ log (2+(t:ℝ)) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) t])
  have hn : 0 ≤ c := by unfold c; positivity
  have he : peak J (fun t => A t - A (q.s k-1) - S t) ≤ point q A S k + c := by
    rw [hp]
    unfold c point
    linarith [hr k t (mem_filter.mp ht).1]
  have h (j : ℕ) (hj : j ∈ longBlocks q k) :
      profit (blockWindow q j) (fun i => A i-A (q.s j-1)) S (q.g (lastDate q j+1)) ≤
        saved q A S j + c := by
    unfold profit
    obtain ⟨i,hi,heq⟩ := peak_witness (blockWindow q j) (fun i =>
      net (A i-A (q.s j-1)) (S i) (q.g (lastDate q j+1)))
    rw [heq]
    apply max_le _ (add_nonneg (le_max_right _ _) hn)
    rw [net_eq_min]
    apply min_le_of_right_le
    have hit : (i:ℝ) ≤ t := Nat.cast_le.mpr (((mem_Icc.mp hi).2.trans
      (block_order q (mem_range.mp (mem_filter.mp hj).1)).le).trans
      (mem_Icc.mp (mem_filter.mp ht).1).1)
    have hh := mul_le_mul_of_nonneg_left (log_le_log
      (by positivity : (0:ℝ) < 2+i) (add_le_add_right hit 2)) hd
    apply le_trans _ (add_le_add_left (le_max_left _ _) _)
    unfold c point
    linarith [hr j i hi]
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  have hb : ((longBlocks q k).card+1:ℝ)*c ≤ 2*resetBuffer q u := hu t ht
  unfold raw terminal
  simp only [J,k] at he hh hb
  linarith only [he,hh,hb]

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


theorem full_of_end (q : Resets) (v : ℝ)
    {I χ τ : ℝ} (hτ : 0 < τ) (h : χ < I)
    (he : Summable (endMass q I v χ τ)) :
    Summable (maskedMass q Set.univ I v χ τ) := by
  let E := fun k => {x | Long q k ∧ 0 < terminal q (info I (√v) x) (scale χ τ x) k}
  have hs : Summable (fun k => canonicalWalk.real (E k)) := by
    refine he.congr fun k => ?_
    by_cases hk : Long q k <;> simp [endMass,E,hk]
  have hh := hs.tsum_ofReal_ne_top
  simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  by_contra hd
  have ha := (ae_eventually_notMem hh).and
    ((rising q (√v) τ h).and (masked_gaussian_alternative q Set.univ I v χ hτ))
  obtain ⟨x,hx,⟨C,D,hc,hd',hr⟩,_,hf⟩ := ha.exists
  apply hf hd
  filter_upwards [(eligible_block_tendsto q).eventually hx,dominates q _ _ hc hd' hr] with u hu hb hu'
  have hc' : 2*resetBuffer q u < randomScore q Set.univ I v χ τ x u :=
    (selection_iff _ _ _).mp hu'
  rw [raw_eq] at hc'
  exact hu ⟨eligible_long q u,by linarith⟩
end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


theorem strip (q : Resets) (I v χ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Summable fun u => canonicalWalk.real
      {x | |randomScore q Set.univ I v χ τ x u| ≤ 2*resetBuffer q u} := by
  have h := lateTests_cofinite q
  rcases (lateTests q).finite_or_infinite with hf|hf
  · let _ := finite_of_finite_compl h hf
    exact Summable.of_finite
  obtain ⟨e⟩ := nonempty_nat_equiv hf
  rw [summable_cofinite_index h e]
  let p := resetSchedule q e
  let N := observationCount Set.univ
  let D := fun t : ℕ => χ*(t:ℝ)
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ ((schedule_margins p hτ).mul_left 4)
  intro i
  let ν := walkMeasure canonicalWalk (fun k x => x k) (p.t i) (width p i)
  let _ : IsProbabilityMeasure ν := walkMeasure_prob _ canonical_measurable _ _
  have hp : 0 < Irregular.scale p τ i := by
    have hw := (width_bounds p i).1
    unfold Irregular.scale
    positivity
  have hh := walk_marginal_law canonical_measurable canonical_independent canonical_law
    (p.P i) N I (√v) τ D (p.t i) (width p i) (width_bounds p i).1 (width_bounds p i).2
    (prior_gap p i) (p.first i) {z : ℝ | |z| ≤ 2 * buffer p i}
    (measurableSet_le (show Measurable (fun x : ℝ => |x|) from continuous_abs.measurable) measurable_const)
  simp only [Set.mem_ofPred_eq, injectFresh_value _ (schedule_separated p i)] at hh
  apply le_trans hh.le
  refine (fresh_strip_bound ν (measurable_walk_value (p.P i) N I (√v) τ D) hp
    (show 0 ≤ 2 * buffer p i by unfold buffer; positivity)).trans ?_
  exact le_of_eq (by ring)

def relaxed (q : Resets) (I v χ τ : ℝ) (u : Eligible q) :=
  canonicalWalk.real {x | -(2*resetBuffer q u) ≤ raw q (info I (√v) x) (scale χ τ x) u}

theorem relaxed_sum (q : Resets) (I v χ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hs : Summable (maskedMass q Set.univ I v χ τ)) : Summable (relaxed q I v χ τ) := by
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ (hs.add (strip q I v χ hτ))
  intro u
  let F := fun x => randomScore q Set.univ I v χ τ x u
  refine le_trans ?_ (measureReal_union_le (μ := canonicalWalk) {x | 0 < F x}
    {x | |F x| ≤ 2*resetBuffer q u})
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change -(2*resetBuffer q u) ≤ raw q _ _ u at hx
  rw [← raw_eq] at hx
  by_cases hh : 0 < F x
  · exact Or.inl hh
  exact Or.inr (abs_le.mpr ⟨hx,(le_of_not_gt hh).trans (by unfold resetBuffer; positivity)⟩)

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


def pair (q : Resets) (k : ℕ) := (Nat.log 2 (lastDate q k),k)

theorem last_mem (q : Resets) {k : ℕ} (h : Long q k) :
    lastDate q k ∈ eligibleTimes q (pair q k) := by
  have hb := block_bounds q k
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.2,le_rfl⟩,Nat.pow_log_le_self _ (hb.1.trans_le hb.2).ne',
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _,h⟩

def endpoint (q : Resets) (k : {k // Long q k}) : Eligible q :=
  ⟨pair q k.val,_,last_mem q k.property⟩

theorem endpoint_inj (q : Resets) : Function.Injective (endpoint q) :=
  fun _ _ h => Subtype.ext (congrArg (fun u : Eligible q => u.val.2) h)

theorem lower (q : Resets) (A S : ℕ → ℝ) (u : Eligible q)
    (hu : lastDate q u.val.2 ∈ eligibleTimes q u.val)
    {c : ℝ} (hc : 0 ≤ c)
    (hh : ∀ j ∈ longBlocks q u.val.2, q.g (lastDate q j+1) - S (lastDate q j) ≤ c) :
    terminal q A S u.val.2 ≤ raw q A S u + ((longBlocks q u.val.2).card:ℝ)*c := by
  have h (j : ℕ) (hj : j ∈ longBlocks q u.val.2) :
      saved q A S j ≤ profit (blockWindow q j) (fun t => A t - A (q.s j-1)) S
        (q.g (lastDate q j+1)) + c := by
    unfold saved profit
    apply max_le _ (add_nonneg (le_max_right _ _) hc)
    refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    have he : lastDate q j ∈ (blockWindow q j).times :=
      mem_Icc.mpr ⟨(block_bounds q j).2,le_rfl⟩
    refine le_trans ?_ (add_le_add_left (le_peak _ _ he) _)
    rw [net_eq_min,← sub_le_iff_le_add]
    unfold point
    apply le_min <;> linarith [hh j hj]
  have hp := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hp
  have ht : point q A S u.val.2 ≤ peak (exactCalendar q u).test.J
      (fun t => A t - A (q.s u.val.2-1) - S t) :=
    le_peak (exactCalendar q u).test.J (fun t => A t - A (q.s u.val.2-1) - S t) (t := lastDate q u.val.2) hu
  unfold terminal raw
  linarith only [hp, ht]

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


theorem clip_tail {Y : (ℕ → ℝ) → ℝ} {v : NNReal} {c D r : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hlaw : HasLaw Y (gaussianReal 0 v) canonicalWalk)
    (hv : (v : ℝ) ≤ D * r) (i : ℕ) :
    canonicalWalk.real {ω | c*r + (2 * (D/c)) * log (2+i:ℝ) ≤ Y ω} ≤
      1 / (2+i:ℝ)^4 := by
  have hi : Integrable (fun ω => exp (2*c/D * Y ω)) canonicalWalk := by
    rw [← mgf_pos_iff, mgf_gaussianReal hlaw]
    exact exp_pos _
  have h := measure_ge_le_exp_cgf (c*r + (2 * (D/c)) * log (2+i:ℝ)) (show 0 ≤ 2*c/D by positivity) hi
  rw [cgf_gaussianReal hlaw, zero_mul, zero_add] at h
  rw [show 1/(2+i:ℝ)^4 = exp (-4 * log (2+i:ℝ)) by
    rw [neg_mul,exp_neg,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log (by positivity)]
    norm_num]
  refine h.trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ -(2*c/D)*(c*r + (2 * (D/c)) * log (2+i:ℝ)) + D*r*(2*c/D)^2/2 := by gcongr
    _ = _ := by field_simp; ring


def cost (γ χ τ : ℝ) := 2 * ((τ^2+1)/(χ-γ))

def bad (q : Resets) (γ χ τ : ℝ) (k : ℕ) :=
  ⋃ j ∈ longBlocks q k, {x | γ + cost γ χ τ * log (2+(k:ℝ)) <
    q.g (lastDate q j+1) - scale χ τ x (lastDate q j)}

theorem bad_sum (q : Resets) (τ : ℝ) {γ χ : ℝ} (hg : γ < χ)
    (hb : ∀ j, q.g (lastDate q j+1) ≤ γ*((lastDate q j:ℝ)+1)) :
    Summable (fun k => canonicalWalk.real (bad q γ χ τ k)) := by
  have ht := (summable_nat_add_iff 2).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide))
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun k => ?_) ht
  unfold bad
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  apply le_trans (b := ∑ _j ∈ longBlocks q k, 1/(2+(k:ℝ))^4)
  · refine sum_le_sum fun j _ => ?_
    have hl := gaussianReal_const_mul (canonical_walk_law 1 (lastDate q j)) (-τ)
    rw [mul_zero] at hl
    have he := clip_tail (sub_pos.mpr hg) (by positivity : 0 < τ^2+1) hl
      (r := (lastDate q j:ℝ)) (by
        rw [NNReal.coe_mul,NNReal.coe_natCast]
        change (-τ)^2 * _ ≤ _
        rw [neg_sq]
        gcongr
        exact le_add_of_nonneg_right zero_le_one) k
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) he
    intro x hx
    simp only [Set.mem_ofPred_eq,cost,scale] at hx ⊢
    linarith [hb j]
  rw [sum_const,nsmul_eq_mul]
  simp only [Nat.cast_add,Nat.cast_ofNat,add_comm (k:ℝ) 2]
  have hk : ((longBlocks q k).card:ℝ) ≤ k := by
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (card_range k).le)
  field_simp
  nlinarith

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


def restrict (q : Resets) (f : Eligible q → ℝ) (k : ℕ) :=
  if h : Long q k then f (endpoint q ⟨k,h⟩) else 0

theorem restricted (q : Resets) {f : Eligible q → ℝ} (hs : Summable f) :
    Summable (restrict q f) := by
  have h : Summable (restrict q f ∘ (Subtype.val : {k // Long q k} → ℕ)) := by
    refine (hs.comp_injective (endpoint_inj q)).congr fun k => ?_
    simp [restrict,k.property]
  refine (summable_subtype_iff_indicator (s := {k | Long q k})).mp h |>.congr fun k => ?_
  by_cases hk : Long q k <;> simp [restrict,hk]

theorem end_of_full (q : Resets) (I v : ℝ) {γ χ τ : ℝ} (hτ : 0 < τ)
    (hγ : 0 ≤ γ) (hg : γ < χ)
    (hb : ∀ j, q.g (lastDate q j+1) ≤ γ*((lastDate q j:ℝ)+1))
    (hs : Summable (maskedMass q Set.univ I v χ τ)) :
    Summable (endMass q I v χ τ) := by
  have hd : 0 ≤ cost γ χ τ := by
    have := sub_pos.mpr hg
    unfold cost
    positivity
  have hr := good_blocks q (rent q hγ hd)
  refine ((restricted q (relaxed_sum q I v χ hτ hs)).add (bad_sum q τ hg hb)).of_norm_bounded_eventually_nat ?_
  filter_upwards [hr] with k hk
  simp only [endMass,restrict]
  by_cases hl : Long q k
  · rw [ite_eq_left hl,dite_eq_left hl,Real.norm_of_nonneg measureReal_nonneg]
    let u := endpoint q ⟨k,hl⟩
    have hu : lastDate q k ∈ eligibleTimes q u.val := last_mem q hl
    unfold relaxed
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
    intro x hx
    by_cases he : x ∈ bad q γ χ τ k
    · exact Or.inr he
    left
    let c := γ+cost γ χ τ * log (2+(k:ℝ))
    have hn : 0 ≤ c := add_nonneg hγ (mul_nonneg hd
      (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k])))
    have ha : (k:ℝ) ≤ lastDate q k :=
      Nat.cast_le.mpr ((q.mono.id_le k).trans (block_bounds q k).2)
    have hc : ((longBlocks q k).card:ℝ)*c ≤ 2*resetBuffer q u := by
      refine le_trans ?_ (hk u rfl _ hu)
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (add_le_add_right (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
          (add_le_add_right ha 2)) hd) _) hn (by positivity)
    have ht := lower q (info I (√v) x) (scale χ τ x) u hu hn fun j hj =>
      le_of_not_gt fun hh => he (Set.mem_iUnion₂.mpr ⟨j,hj,hh⟩)
    change 0 < terminal q _ _ u.val.2 at hx
    change -(2*resetBuffer q u) ≤ raw q (info I (√v) x) (scale χ τ x) u
    change ((longBlocks q u.val.2).card:ℝ)*c ≤ _ at hc
    linarith only [hc,ht,hx]
  rw [ite_eq_right hl,dite_eq_right hl,norm_zero,zero_add]
  exact measureReal_nonneg

theorem supercritical_iff (q : Resets) (v : ℝ) {γ I χ τ : ℝ} (hτ : 0 < τ)
    (hγ : 0 ≤ γ) (hg : γ < χ)
    (hb : ∀ j, q.g (lastDate q j+1) ≤ γ*((lastDate q j:ℝ)+1)) (h : χ < I) :
    Summable (maskedMass q Set.univ I v χ τ) ↔ Summable (endMass q I v χ τ) :=
  ⟨end_of_full q I v hτ hγ hg hb,full_of_end q v hτ h⟩


theorem subcritical (q : Resets) (v : ℝ) {I χ τ : ℝ} (hτ : 0 < τ)
    (hi : 0 ≤ I) (h : I < χ) :
    Summable (maskedMass q Set.univ I v χ τ) := by
  refine subcritical_mass q Set.univ v hi hτ (sub_pos.mpr h) (Eventually.of_forall fun t => ?_)
  rw [sub_sub_cancel]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (observationCount_le _ _)) hi

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


def motion (a τ : ℝ) := blockMotion id 0 a τ

theorem motion_eq (a τ : ℝ) (t : ℕ) (x : ℕ → ℝ) :
    motion a τ t x = a*streamWalk 0 x t - τ*streamWalk 1 x t := by
  simp [motion,blockMotion,streamWalk]

def credit (q : Resets) (χ : ℝ) (j : ℕ) :=
  max (q.g (lastDate q j + 1) - χ*((q.s j-1:ℕ):ℝ)) 0

def deficit (q : Resets) (χ : ℝ) (k : ℕ) :=
  χ*((q.s k-1:ℕ):ℝ) - ∑ j ∈ longBlocks q k, credit q χ j

def critMass (q : Resets) (v χ τ : ℝ) (k : ℕ) :=
  if Long q k then
    (gaussianReal 0 (((v+τ^2)*((lastDate q k:ℝ)-((q.s k-1:ℕ):ℝ))).toNNReal)).real
      (Set.Ioi (deficit q χ k))
  else 0

theorem critMass_eq (q : Resets) {v : ℝ} (hv : 0 ≤ v) (χ τ : ℝ) {k : ℕ}
    (hk : Long q k) : critMass q v χ τ k =
    canonicalWalk.real {x | deficit q χ k <
      motion (√v) τ (lastDate q k) x - motion (√v) τ (q.s k-1) x} := by
  have hl := blockMotion_increment_law id 0 (√v) τ monotone_id _ _
    ((Nat.sub_le (q.s k) 1).trans (block_bounds q k).2)
  have he (t : ℕ) : blockVariance id 0 (√v) τ t = (v+τ^2)*t := by
    simp [blockVariance,Real.sq_sqrt hv,add_mul]
  rw [he,he,← mul_sub] at hl
  rw [critMass,ite_eq_left hk,Measure.real,← hl.map_eq,
    Measure.map_apply_of_aemeasurable hl.aemeasurable measurableSet_Ioi]
  rfl

def rad (n : ℕ) := (n:ℝ)^(3/5:ℝ)
def calm (x : ℕ → ℝ) (n : ℕ) := ∀ t, t ≤ n →
  |streamWalk 0 x t| ≤ rad n ∧ |streamWalk 1 x t| ≤ rad n

theorem calm_sum {n : ℕ → ℕ} (hn : Function.Injective n) :
    Summable (fun k => canonicalWalk.real {x | ¬calm x (n k)}) := by
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_
    (((walk_history_noise 0).add (walk_history_noise 1)).comp_injective hn)
  intro k
  simp only [Function.comp_apply]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
  intro x hx
  by_contra! h
  exact hx fun t ht => ⟨le_of_not_gt fun he => h (Or.inl ⟨t,ht,he⟩),
    le_of_not_gt fun he => h (Or.inr ⟨t,ht,he⟩)⟩

theorem last_mono (q : Resets) : StrictMono (lastDate q) :=
  fun _ j h => (block_order q h).trans_le (block_bounds q j).2

theorem motion_cross (q : Resets) (a τ z : ℝ) (k : ℕ) :
    canonicalWalk.real {x | ∃ t ∈ (blockWindow q k).times, z < motion a τ t x} ≤
      2*canonicalWalk.real {x | z < motion a τ (lastDate q k) x} := by
  exact first_crossing_bound canonicalWalk _ _ _ _
    (measurable_blockMotion id 0 a τ)
    (fun t h => blockMotion_indep id 0 a τ monotone_id (mem_Icc.mp h).2)
    (fun t h => gaussian_nonnegative_half _ (blockMotion_increment_law id 0 a τ
      monotone_id _ _ (mem_Icc.mp h).2))

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


theorem gauss_window {Y : (ℕ → ℝ) → ℝ} {v c r : ℝ} (z : ℝ)
    (hc : 0 < c) (hv : c^2 ≤ v) (hr : 0 ≤ r)
    (hl : HasLaw Y (gaussianReal 0 v.toNNReal) canonicalWalk) :
    canonicalWalk.real {x | |Y x-z| ≤ r} ≤ 2*(r/c) := by
  have hp := lt_of_lt_of_le (sq_pos_of_pos hc) hv
  have ht := brownian_normal hp hl
  have hh := gaussian_affine_strip (-z) (sqrt_pos.mpr hp) hr
  have hm : MeasurableSet {y : ℝ | |-z+√v*y| ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [Measure.real,← ht.map_eq,Measure.map_apply_of_aemeasurable ht.aemeasurable hm] at hh
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hr hc (Real.le_sqrt_of_sq_le hv)) zero_le_two))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change |-z + √v*(Y x/√v)| ≤ r
  rwa [mul_div_cancel₀ _ (sqrt_pos.mpr hp).ne',add_comm,← sub_eq_add_neg]

def band (q : Resets) (a χ τ : ℝ) (u : Eligible q) :=
  canonicalWalk.real {x | |motion a τ (lastDate q u.val.2) x-deficit q χ u.val.2|
    ≤ 2*resetBuffer q u}

theorem band_sum (q : Resets) (a χ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Summable (band q a χ τ) := by
  have h := lateTests_cofinite q
  rcases (lateTests q).finite_or_infinite with hf|hf
  · let _ := finite_of_finite_compl h hf
    exact Summable.of_finite
  obtain ⟨e⟩ := nonempty_nat_equiv hf
  rw [summable_cofinite_index h e]
  let p := resetSchedule q e
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ ((schedule_margins p hτ).mul_left 4)
  intro i
  let u := (e i).val
  let n := lastDate q u.val.2
  have hw := width_bounds p i
  have hp : 0 < Irregular.scale p τ i := by
    have := hw.1
    unfold Irregular.scale
    positivity
  have hn : width p i ≤ n := hw.2.trans (firstTest_spec q u).1.2
  have hv : (Irregular.scale p τ i)^2 ≤ blockVariance id 0 a τ n := by
    unfold Irregular.scale
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (sq_nonneg _)).trans
      (block_variance_bounds id 0 a τ monotone_id (fun _ => le_rfl) n).1
  refine (gauss_window (deficit q χ u.val.2) hp hv
    (show 0 ≤ 2*buffer p i by unfold buffer; positivity)
    (blockMotion_law id 0 a τ monotone_id n)).trans ?_
  exact le_of_eq (by ring)

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


def err (q : Resets) (B : ℝ) (k : ℕ) :=
  (((longBlocks q k).card:ℝ)+1)*B*rad (q.s k)

theorem err_small (q : Resets) {B : ℝ} (hb : 0 ≤ B) :
    ∀ᶠ k in atTop, err q B k ≤ (q.s k:ℝ)^(2/3:ℝ) := by
  let K := 2/q.δ
  have hn : 0 ≤ K := div_nonneg zero_le_two q.pos.le
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/30)).bound
    (by norm_num : (0:ℝ)<1)
  have hs : Tendsto q.s atTop atTop := tendsto_atTop_mono q.mono.id_le tendsto_id
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hs).eventually hl,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/30)).comp (tendsto_natCast_atTop_atTop.comp hs)).eventually
      (eventually_ge_atTop ((2*K+1)*B)), hs.eventually (eventually_ge_atTop 2)]
    with k hh hu ht
  have ht₂ : 2 ≤ (q.s k:ℝ) := by exact_mod_cast ht
  have ht₀ : 0 < (q.s k:ℝ) := by linarith
  have ht₁ : 1 ≤ (q.s k:ℝ) := by linarith
  let r := (q.s k:ℝ)^(1/30:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow ht₁ (by norm_num)
  have he : log (2+(q.s k:ℝ)) ≤ 2*r := by
    have h : 2+(q.s k:ℝ) ≤ (q.s k:ℝ)^2 := by nlinarith
    have he := Real.log_le_log (by positivity) h
    rw [Real.log_pow,Nat.cast_ofNat] at he
    simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg ht₁),
      abs_of_nonneg (Real.rpow_nonneg ht₀.le _),one_mul] at hh
    unfold r
    linarith
  have hc : ((longBlocks q k).card:ℝ)+1 ≤ (2*K+1)*r := by
    have hd : ((longBlocks q k).card:ℝ) ≤ K*(2*r) :=
      (long_card_log q k).trans (mul_le_mul_of_nonneg_left he hn)
    linarith only [hr,hd]
  have hr' := zero_le_one.trans hr
  calc
    _ ≤ (2*K+1)*r*B*rad (q.s k) := by unfold err rad; gcongr
    _ = ((2*K+1)*B)*r*rad (q.s k) := by ring
    _ ≤ r*r*rad (q.s k) := by
      have : (2*K+1)*B ≤ r := hu
      unfold rad
      gcongr
    _ = _ := by
      unfold r rad
      rw [← Real.rpow_add ht₀,← Real.rpow_add ht₀]
      norm_num

theorem err_ge (q : Resets) {B : ℝ} (hb : 0 ≤ B) (k : ℕ) :
    B*rad (q.s k) ≤ err q B k := by
  unfold err rad
  gcongr
  exact le_mul_of_one_le_left hb (by simp)

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


theorem deficit_leak (q : Resets) {γ χ B : ℝ} (hγ : 0 ≤ γ) (hg : γ < χ)
    (hb : ∀ j, q.g (lastDate q j+1) ≤ γ*((lastDate q j:ℝ)+1))
    (hB : χ ≤ B) {k : ℕ} (hk : Long q k) :
    (χ-γ)*(q.s k:ℝ) ≤ deficit q χ k + err q B k := by
  have h (j : ℕ) (_hj : j ∈ longBlocks q k) :
      credit q χ j ≤ γ*((lastDate q j:ℝ)-((q.s j-1:ℕ):ℝ)) + γ := by
    have ht : ((q.s j-1:ℕ):ℝ) ≤ lastDate q j :=
      Nat.cast_le.mpr ((Nat.sub_le _ _).trans (block_bounds q j).2)
    unfold credit
    refine max_le ?_ (add_nonneg (mul_nonneg hγ (sub_nonneg.mpr ht)) hγ)
    linarith only [hb j,mul_le_mul_of_nonneg_right hg.le (Nat.cast_nonneg (α:=ℝ) (q.s j-1))]
  have hh := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
  have hd : (∑ j ∈ longBlocks q k, ((lastDate q j:ℝ)-((q.s j-1:ℕ):ℝ))) ≤
      ((q.s k-1:ℕ):ℝ) := longBlocks_drift q id monotone_id (endpoint q ⟨k,hk⟩)
  have hr : 1 ≤ rad (q.s k) := Real.one_le_rpow
    (by exact_mod_cast (block_bounds q k).1) (by norm_num)
  have hp : 0 ≤ B := hγ.trans (hg.le.trans hB)
  have ha : (((longBlocks q k).card:ℝ)+1)*χ ≤ err q B k :=
    (mul_le_mul_of_nonneg_left hB (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hr)
  have he : ((q.s k-1:ℕ):ℝ) = (q.s k:ℝ)-1 := by
    rw [Nat.cast_sub (block_bounds q k).1,Nat.cast_one]
  have hm := mul_le_mul_of_nonneg_left hd hγ
  rw [he] at hm
  unfold deficit
  rw [he]
  linarith only [hh,hm,ha,hγ,mul_le_mul_of_nonneg_left hg.le
    (Nat.cast_nonneg (α:=ℝ) (longBlocks q k).card)]

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


theorem calm_motion {x : ℕ → ℝ} {n : ℕ} (hx : calm x n) {a τ : ℝ}
    (ha : 0 ≤ a) (hτ : 0 < τ) {t : ℕ} (ht : t ≤ n) :
    |motion a τ t x| ≤ (a+τ)*rad n := by
  rw [motion_eq,add_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_pos hτ]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx _ ht).1 ha)
    (mul_le_mul_of_nonneg_left (hx _ ht).2 hτ.le)

theorem price (q : Resets) (χ : ℝ) {a τ B : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hb : 2*a+τ ≤ B) {x : ℕ → ℝ} {k : ℕ} (hx : calm x (q.s k)) {j : ℕ}
    (hj : j ∈ longBlocks q k) {t : ℕ} (ht : t ∈ (blockWindow q j).times) :
    |info χ a x t - info χ a x (q.s j-1) - scale χ τ x t + χ*((q.s j-1:ℕ):ℝ)|
    ≤ B*rad (q.s k) := by
  have hjk := mem_range.mp (mem_filter.mp hj).1
  have hm := calm_motion hx ha hτ ((mem_Icc.mp ht).2.trans (block_order q hjk).le)
  have hw := (hx _ ((Nat.sub_le (q.s j) 1).trans (q.mono.monotone hjk.le))).1
  have he : info χ a x t - info χ a x (q.s j-1) - scale χ τ x t + χ*((q.s j-1:ℕ):ℝ) =
      motion a τ t x - a * streamWalk 0 x (q.s j-1) := by
    rw [motion_eq]
    unfold info scale
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg ha]
  linarith only [hm,mul_le_mul_of_nonneg_left hw ha,mul_le_mul_of_nonneg_right hb
    (show 0 ≤ rad (q.s k) by unfold rad; positivity)]

theorem price_upper (q : Resets) (χ : ℝ) {a τ B : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hb : 2*a+τ ≤ B) {x : ℕ → ℝ} {k : ℕ} (hx : calm x (q.s k)) {j : ℕ}
    (hj : j ∈ longBlocks q k) :
    profit (blockWindow q j) (fun t => info χ a x t - info χ a x (q.s j-1))
      (scale χ τ x) (q.g (lastDate q j+1)) ≤ credit q χ j + B*rad (q.s k) := by
  have hn : 0 ≤ B := by linarith
  apply profit_le _ _ _ _ _ (add_nonneg (le_max_right _ _) (by unfold rad; positivity))
  intro t ht
  rw [net_eq_min]
  refine min_le_of_right_le (le_trans ?_ (add_le_add_left (le_max_left _ _) _))
  linarith only [(abs_le.mp (price q χ ha hτ hb hx hj ht)).2]

theorem price_lower (q : Resets) (χ : ℝ) {a τ B : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hb : 2*a+τ ≤ B) {x : ℕ → ℝ} {k : ℕ} (hx : calm x (q.s k)) {j : ℕ}
    (hj : j ∈ longBlocks q k) :
    credit q χ j ≤ saved q (info χ a x) (scale χ τ x) j + B*rad (q.s k) := by
  have hn : 0 ≤ B := by linarith
  have ht : lastDate q j ∈ (blockWindow q j).times :=
    mem_Icc.mpr ⟨(block_bounds q j).2,le_rfl⟩
  unfold credit saved point
  refine max_le (le_trans ?_ (add_le_add_left (le_max_left _ _) _))
    (add_nonneg (le_max_right _ _) (by unfold rad; positivity))
  linarith only [(abs_le.mp (price q χ ha hτ hb hx hj ht)).1]

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


theorem crossing (q : Resets) (χ : ℝ) {a τ B : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hb : 2*a+τ ≤ B) (u : Eligible q) {x : ℕ → ℝ} (hx : calm x (q.s u.val.2))
    (hp : 0 < raw q (info χ a x) (scale χ τ x) u) :
    ∃ t ∈ (blockWindow q u.val.2).times, deficit q χ u.val.2 - err q B u.val.2 < motion a τ t x := by
  let k := u.val.2
  obtain ⟨t,ht,he⟩ := peak_witness (exactCalendar q u).test.J
    (fun t => info χ a x t - info χ a x (q.s k-1) - scale χ τ x t)
  refine ⟨t,(mem_filter.mp ht).1,?_⟩
  have hh := sum_le_sum (fun j hj => price_upper q χ ha hτ hb hx (j:=j) hj)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  have hw := (abs_le.mp (hx _ (Nat.sub_le (q.s k) 1)).1).1
  have hh' : a ≤ B := by linarith
  have hr : 0 ≤ rad (q.s k) := by unfold rad; positivity
  have hs : -(B*rad (q.s k)) ≤ a * streamWalk 0 x (q.s k-1) := by
    linarith only [mul_le_mul_of_nonneg_left hw ha,mul_le_mul_of_nonneg_right hh' hr]
  have ht' : info χ a x t - info χ a x (q.s k-1) - scale χ τ x t =
      motion a τ t x - χ*((q.s k-1:ℕ):ℝ) - a * streamWalk 0 x (q.s k-1) := by
    rw [motion_eq]
    unfold info scale
    ring
  unfold raw at hp
  rw [he,ht'] at hp
  unfold deficit err
  unfold k at hp hs
  linarith only [hp,hh,hs]

theorem terminal_lower (q : Resets) (χ : ℝ) {a τ B : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hb : 2*a+τ ≤ B) {k : ℕ} {x : ℕ → ℝ} (hx : calm x (q.s k)) :
    motion a τ (lastDate q k) x - deficit q χ k - err q B k ≤
      terminal q (info χ a x) (scale χ τ x) k := by
  have hh := sum_le_sum (fun j hj => price_lower q χ ha hτ hb hx (j:=j) hj)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  have hw := (abs_le.mp (hx _ (Nat.sub_le (q.s k) 1)).1).2
  have hh' : a ≤ B := by linarith
  have hr : 0 ≤ rad (q.s k) := by unfold rad; positivity
  have hs : a*streamWalk 0 x (q.s k-1) ≤ B*rad (q.s k) :=
    (mul_le_mul_of_nonneg_left hw ha).trans (mul_le_mul_of_nonneg_right hh' hr)
  have ht : point q (info χ a x) (scale χ τ x) k =
      motion a τ (lastDate q k) x - χ*((q.s k-1:ℕ):ℝ) - a * streamWalk 0 x (q.s k-1) := by
    rw [motion_eq]
    unfold point info scale
    ring
  unfold terminal deficit err
  rw [ht]
  linarith only [hh,hs]

theorem start_bound (q : Resets) {a τ B : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hb : 2*a+τ ≤ B) {k : ℕ} {x : ℕ → ℝ} (hx : calm x (q.s k)) :
    |motion a τ (q.s k-1) x| ≤ err q B k :=
  (calm_motion hx ha hτ (Nat.sub_le _ _)).trans
    ((mul_le_mul_of_nonneg_right (show a+τ ≤ B by linarith)
      (show 0 ≤ rad (q.s k) by unfold rad; positivity)).trans (err_ge q (by linarith) k))

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


theorem shrink {K : ℝ} (hk : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ K*rad n → (s:ℝ)^(2/3:ℝ) ≤ (n:ℝ)^(9/20:ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/20:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (K^(2/3:ℝ))),eventually_gt_atTop 0]
    with n hn hp s hs
  have hn' : 0 < (n:ℝ) := by positivity
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hs (by norm_num : (0:ℝ) ≤ 2/3)).trans ?_
  unfold rad
  rw [Real.mul_rpow hk.le (by positivity),← Real.rpow_mul hn'.le]
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hn']
  norm_num

def risk (q : Resets) (a χ τ B : ℝ) (k : ℕ) :=
  {x | ¬calm x (q.s k)} ∪ {x | Long q k ∧
    |motion a τ (lastDate q k) x - deficit q χ k| ≤ err q B k}

theorem risk_sum (q : Resets) {a γ χ τ B : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hγ : 0 ≤ γ) (hg : γ < χ)
    (hb : ∀ j, q.g (lastDate q j+1) ≤ γ*((lastDate q j:ℝ)+1))
    (hB : χ ≤ B) :
    Summable (fun k => canonicalWalk.real (risk q a χ τ B k)) := by
  have h1 := calm_sum q.mono.injective
  have h2 := calm_sum (last_mono q).injective
  have h3 := restricted q (band_sum q a χ hτ)
  let d := (χ-γ)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hg)
  let K := (a+τ)/d
  have hK : 0 < K := by unfold K; positivity
  have hel := (last_mono q).tendsto_atTop.eventually (shrink hK)
  refine (h1.add (h2.add h3)).of_norm_bounded_eventually_nat ?_
  filter_upwards [hel,err_small q (hγ.trans (hg.le.trans hB)),history_absorb q (sub_pos.mpr hg)]
    with k hn he ht
  rw [Real.norm_of_nonneg measureReal_nonneg]
  refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
  by_cases hl : Long q k
  · rw [restrict,dite_eq_left hl]
    unfold band
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
    intro x hx
    by_cases hh : calm x (lastDate q k)
    · right
      have hm := (abs_le.mp (calm_motion hh ha hτ le_rfl)).2
      have hp := (abs_le.mp hx.2).1
      have hs : (q.s k:ℝ) ≤ K*rad (lastDate q k) := by
        unfold K
        rw [div_mul_eq_mul_div,le_div_iff₀ hd]
        unfold d
        linarith only [hm,hp,deficit_leak q hγ hg hb hB hl,he,ht.2]
      exact hx.2.trans (he.trans ((hn _ hs).trans
        (physical_buffer q (endpoint q ⟨k,hl⟩) (t:=lastDate q k) (last_mem q hl))))
    exact Or.inl hh
  rw [restrict,dite_eq_right hl,add_zero]
  simp only [hl,false_and,Set.ofPred_false,measureReal_empty]
  exact measureReal_nonneg

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


theorem crit_of_end (q : Resets) {v χ τ B : ℝ} (hv : 0 ≤ v) (hτ : 0 < τ)
    (hb : 2*√v+τ ≤ B)
    (hr : Summable (fun k => canonicalWalk.real (risk q (√v) χ τ B k)))
    (he : Summable (endMass q χ v χ τ)) :
    Summable (critMass q v χ τ) := by
  have hp : ∀ k, 0 ≤ critMass q v χ τ k := by
    intro k
    unfold critMass
    split
    · exact measureReal_nonneg
    exact le_rfl
  refine Summable.of_nonneg_of_le hp (fun k => ?_) (hr.add he)
  by_cases hl : Long q k
  · rw [critMass_eq q hv χ τ hl,endMass,ite_eq_left hl]
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
    intro x hx
    by_cases hh : x ∈ risk q (√v) χ τ B k
    · exact Or.inl hh
    right
    have hm : calm x (q.s k) := by_contra fun hn => hh (Or.inl hn)
    have hw := terminal_lower q χ (sqrt_nonneg v) hτ hb hm
    by_contra ht
    apply hh
    refine Or.inr ⟨hl,abs_le.mpr ⟨?_,?_⟩⟩
    · change deficit q χ k < motion (√v) τ (lastDate q k) x -
        motion (√v) τ (q.s k-1) x at hx
      linarith only [hx,(abs_le.mp (start_bound q (sqrt_nonneg v) hτ hb hm)).1]
    change ¬0 < terminal q (info χ (√v) x) (scale χ τ x) k at ht
    linarith only [hw,ht]
  rw [critMass,ite_eq_right hl,endMass,ite_eq_right hl,add_zero]
  exact measureReal_nonneg

def high (q : Resets) (a χ τ B : ℝ) (k : ℕ) := {x | Long q k ∧
  ∃ t ∈ (blockWindow q k).times, deficit q χ k - err q B k < motion a τ t x}

theorem high_sum (q : Resets) {v χ τ B : ℝ} (hv : 0 ≤ v) (hτ : 0 < τ)
    (hb : 2*√v+τ ≤ B)
    (hr : Summable (fun k => canonicalWalk.real (risk q (√v) χ τ B k)))
    (hc : Summable (critMass q v χ τ)) :
    Summable (fun k => canonicalWalk.real (high q (√v) χ τ B k)) := by
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun k => ?_)
    ((hr.add hc).mul_left 2)
  by_cases hl : Long q k
  · rw [critMass_eq q hv χ τ hl]
    simp only [high,hl,true_and]
    refine (motion_cross q (√v) τ _ k).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
    intro x hx
    by_cases hh : x ∈ risk q (√v) χ τ B k
    · exact Or.inl hh
    right
    have hm : calm x (q.s k) := by_contra fun hn => hh (Or.inl hn)
    have hw := (abs_le.mp (start_bound q (sqrt_nonneg v) hτ hb hm)).2
    by_contra ht
    apply hh
    change deficit q χ k - err q B k < motion (√v) τ (lastDate q k) x at hx
    change ¬ deficit q χ k < motion (√v) τ (lastDate q k) x -
      motion (√v) τ (q.s k-1) x at ht
    exact Or.inr ⟨hl,abs_le.mpr ⟨by linarith only [hx],by linarith only [ht,hw]⟩⟩
  simp only [high,critMass,hl,false_and,Set.ofPred_false,measureReal_empty,ite_false,add_zero]
  exact mul_nonneg zero_le_two measureReal_nonneg

theorem critical_iff (q : Resets) {v γ χ τ : ℝ} (hv : 0 ≤ v) (hτ : 0 < τ)
    (hγ : 0 ≤ γ) (hg : γ < χ)
    (hb : ∀ j, q.g (lastDate q j+1) ≤ γ*((lastDate q j:ℝ)+1)) :
    Summable (maskedMass q Set.univ χ v χ τ) ↔ Summable (critMass q v χ τ) := by
  let B := max χ (2*√v+τ)
  have hB : 2*√v+τ ≤ B := le_max_right _ _
  have hr := risk_sum q (sqrt_nonneg v) hτ hγ hg hb (le_max_left χ (2*√v+τ))
  constructor
  · exact fun hs => crit_of_end q hv hτ hB hr (end_of_full q χ v hτ hγ hg hb hs)
  intro hc
  have hh := (high_sum q hv hτ hB hr hc).tsum_ofReal_ne_top
  have hl := (calm_sum q.mono.injective).tsum_ofReal_ne_top
  simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh hl
  by_contra hd
  have ha := (ae_eventually_notMem hh).and
    ((ae_eventually_notMem hl).and (masked_gaussian_alternative q Set.univ χ v χ hτ))
  obtain ⟨x,hx,hy,_,hf⟩ := ha.exists
  apply hf hd
  filter_upwards [(eligible_block_tendsto q).eventually hx,
    (eligible_block_tendsto q).eventually hy] with u hu hm hs
  have hc' : 2*resetBuffer q u < randomScore q Set.univ χ v χ τ x u :=
    (selection_iff _ _ _).mp hs
  rw [raw_eq] at hc'
  have hx' : calm x (q.s u.val.2) := by_contra hm
  exact hu ⟨eligible_long q u,crossing q χ (sqrt_nonneg v) hτ hB u hx'
    (lt_trans (by unfold resetBuffer; positivity) hc')⟩

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


open SequenceLaw FilterChain RowModel Rows

def passes (r : Resets) (I v χ τ : ℝ) : Prop :=
  if I < χ then True else if I = χ then Summable (critMass r v χ τ)
    else Summable (endMass r I v χ τ)

theorem passes_iff (q : Resets) {I v γ χ τ : ℝ} (hi : 0 ≤ I) (hv : 0 ≤ v)
    (hτ : 0 < τ) (hγ : 0 ≤ γ) (hg : γ < χ) (hb : ∀ j : ℕ, q.g j ≤ γ*j) :
    passes q I v χ τ ↔ Summable (maskedMass q Set.univ I v χ τ) := by
  have he (j : ℕ) : q.g (lastDate q j+1) ≤ γ*((lastDate q j:ℝ)+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hb (lastDate q j+1)
  unfold passes
  split
  next h => exact iff_of_true trivial (subcritical q v hτ hi h)
  next h =>
    split
    next h' => subst I; exact (critical_iff q hv hτ hγ hg he).symm
    next h' => exact (supercritical_iff q v hτ hγ hg he (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h'))).symm

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (b : Rows I A)

theorem info_nonnegative : 0 ≤ ∫ t, t ∂infoLaw b (weights b) := by
  rw [infoLaw,integral_map (measurable_of_countable (SequenceLaw.info b)).aemeasurable
    (by fun_prop),integral_prod _ Integrable.of_finite]
  apply integral_nonneg
  intro i
  let f := fun y : A => log ((b.W i).real {y}/b.ref.real {y})
  change 0 ≤ ∫ u, f (u i) ∂Measure.pi b.W
  have he : (∫ u, f (u i) ∂Measure.pi b.W) = ∫ y, f y ∂b.W i := by
    exact pull_mean (measurePreserving_eval b.W i) (g:=f)
      (measurable_of_countable _).aestronglyMeasurable
  rw [he,integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  have hh : ∑ y, ((b.W i).real {y} - b.ref.real {y}) = 0 := by
    rw [sum_sub_distrib,sum_measureReal_singleton,sum_measureReal_singleton,
      coe_univ,probReal_univ,probReal_univ,sub_self]
  refine hh.ge.trans (sum_le_sum fun y _ => ?_)
  by_cases h : (b.W i).real {y} = 0
  · rw [h,zero_mul]
    exact sub_nonpos.mpr measureReal_nonneg
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  have ht := Real.log_le_sub_one_of_pos (div_pos (b.positive_real y) hp)
  rw [Real.log_div (b.positive_real y).ne' h] at ht
  have hs := mul_le_mul_of_nonneg_right ht hp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h] at hs
  unfold f
  rw [Real.log_div h (b.positive_real y).ne']
  linarith

theorem rows_distinct (hp : 0 < ∫ t, t ∂infoLaw b (weights b)) :
    ¬ ∃ q, ∀ x, b.row x = q := by
  rintro ⟨q,hq⟩
  have hw (i : I) : b.W i = q := by
    have h := b.endpoints i
    have ht : b.left i ∈ Set.Ico (0:ℝ) 1 := ⟨h.1,h.2.1.trans_le h.2.2⟩
    have hl := ((b.partition _ ht).2 i (mem_univ _)).mp ⟨le_rfl,h.2.1⟩
    simpa only [Rows.row,Int.fract_eq_self.mpr ht,← hl] using hq (b.left i)
  have hv (y : A) : b.ref.real {y} = q.real {y} := by
    rw [b.mixture]
    simp only [hw,← sum_mul]
    rw [partition_length b.partition (fun i _ => ⟨(b.endpoints i).1,
      (b.endpoints i).2.1.le,(b.endpoints i).2.2⟩),one_mul]
  have hz : SequenceLaw.info b = fun _ => 0 := by
    ext x
    unfold SequenceLaw.info
    rw [hw,← hv,div_self (b.positive_real _).ne',Real.log_one]
  rw [infoLaw,integral_map (measurable_of_countable (SequenceLaw.info b)).aemeasurable
    (by fun_prop),hz] at hp
  simp at hp

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.FullClock
open scoped Classical Topology


open SequenceLaw FilterChain RowModel Rows Recovery
variable {m : Measure ℝ} [IsProbabilityMeasure m] {κ : Type*} (p : ℕ → Binning m κ)

def finiteResets (r : Resets) (C : ℝ) :=
  ∀ k, ∃ s : Finset κ, (∀ x, (p (r.s k)).g x ∈ s) ∧
    (s.card:ℝ) ≤ C * exp (r.g (r.s k))

theorem capped {r : Resets} {C : ℝ} (hc : finiteResets p r C) :
    countCap p r C := by
  intro k
  obtain ⟨t,ht,hh⟩ := hc k
  exact ⟨t,ae_of_all _ ht,hh⟩

theorem asReading {r : Resets} {C : ℝ} (hc : finiteResets p r C) :
    ∃ u : ℕ → Reading m κ,
      (∀ j, ((u j).T.card:ℝ) ≤ C * exp (r.g ((sparseResets r).s j))) ∧
      ∀ j, (u j).g = (p ((sparseResets r).s j)).g := by
  choose T hT h using hc
  have ht (k : ℕ) (i : κ) (_hi : i ∈ T k) : MeasurableSet {x | (p (r.s k)).g x = i} := by
    by_cases he : i ∈ (p (r.s k)).T
    · exact (p _).ht i he
    have hf : {x | (p (r.s k)).g x = i} = ∅ := Set.eq_empty_of_forall_notMem
      fun x hx => he ((show (p (r.s k)).g x = i from hx) ▸ (p _).hg x)
    rw [hf]
    exact MeasurableSet.empty
  exact ⟨fun j => ⟨T (keepIndex r j),(p (r.s (keepIndex r j))).g,hT _,ht _⟩,
    fun _ => h _,fun _ => rfl⟩

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]

omit [MeasurableSingletonClass A] [Fintype A] in
theorem respects (e : RowModel m q I κ)
    (he : ∀ j, (e.readout j).g = (p (e.r.s j)).g) :
    e.Respects (packet p) := by
  intro j x v w h
  rw [he] at h
  ext i
  by_cases h' : i = e.r.s j
  · subst i
    simpa only [packet,Function.update_self] using h
  simp only [packet,Function.update_of_ne h']


variable [MeasurableSpace κ] [StandardBorelSpace κ]

def identifies (p : ℕ → Binning m κ) (w : ℕ → κ) (P : Measure (Physical A))
    (L : Scales → ℝ) : Prop :=
  (P.map (fun z => exp (z.1.2+L z.1.1)) ≪ volume) ∧
  (∀ᵐ z ∂P, corrected z (cumMean p w) (z.1.2+L z.1.1)) ∧
  (∀ U : Set (Letters A), InCompletedTail (P.map Prod.snd) U →
    ∃ E : Set ℝ, MeasurableSet E ∧
      {z : Physical A | exp (z.1.2+L z.1.1) ∈ E} =ᵐ[P] Prod.snd ⁻¹' U) ∧
  ∀ s : Set ℝ, MeasurableSet s →
    ∃ U : Set (Letters A), MeasurableSet U ∧ InCompletedTail (P.map Prod.snd) U ∧
      {z : Physical A | exp (z.1.2+L z.1.1) ∈ s} =ᵐ[P] Prod.snd ⁻¹' U

def classified (r : Resets) (p : ℕ → Binning m κ) (q : ℕ → Measure A)
    [∀ j, IsProbabilityMeasure (q j)] (ν : Measure (ℕ → κ))
    (K : Kernel (ℕ → κ) (Physical A)) (test : Prop) : Prop :=
  (test → ∀ᵐ w ∂ν, conditionalConclusion q ((K w).map Prod.snd)) ∧
  (¬test → (∀ᵐ w ∂ν, ∀ n : ℕ, (Measure.infinitePi q).map (dropLetters n) ⟂ₘ
      ((K w).map Prod.snd).map (dropLetters n)) ∧
    ((Summable fun k => exp (-2*r.g (r.s k))) →
      ∃ L : Scales → ℝ, Measurable L ∧ ∀ᵐ w ∂ν, identifies p w (K w) L)) ∧
  (¬(Summable fun k => exp (-2*r.g (r.s k))) →
    ∀ᵐ w ∂ν, ∀ U : Set (Letters A), InCompletedTail ((K w).map Prod.snd) U →
      (K w).map Prod.snd U = 0 ∨ (K w).map Prod.snd Uᶜ = 0)

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.FullClock
open scoped Classical
open SequenceLaw FilterChain RowModel Rows
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [StandardBorelSpace A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

open Endpoint Observer Recovery
set_option maxHeartbeats 2000000 in
include l in
theorem masked_classification (r : Resets) (hq : ∀ j ∈ O, q j = b.ref)
    {B : ℝ} (hw : ∀ᵐ w ∂μ₀, |w| ≤ B)
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (hinfo : (∫ t, t ∂infoLaw b (weights b)) = m₀)
    (hvar : (∫ x, (log x - χ)^2 ∂m) = σ^2)
    (hdisp : (∫ y, (y-m₀)^2 ∂infoLaw b (weights b)) = v)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hupper : ∀ y, log (1/b.ref.real {y}) ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hχ : γ < χ) (hg' : ∀ j : ℕ, r.g j ≤ γ*j)
    {κ : Type*} [MeasurableSpace κ] [StandardBorelSpace κ] (p : ℕ → Binning m κ)
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    {Γ C : ℝ} (hΓ : χ < Γ) (hC : 0 < C) (hm : Monotone (r.g ∘ r.s))
    (hs : Observer.Reports r (packet p) l.a l.d Γ C)
    (hf : MeasurePreserving (packet p) (Measure.infinitePi fun _ : ℕ => m) ν)
    (hcap : finiteResets p r C) (hf₀ : ∀ j, 0 ≤ r.g j) :
    ∃ K : Kernel (ℕ → κ) (Physical A), IsMarkovKernel K ∧
      ν ⊗ₘ K = (b.experiment O q (fun _ => m) μ₀ hq).map (fun z => (packet p z.1.1,z)) ∧
      classified r p q ν K (Summable (maskedMass r O m₀ v χ σ)) := by

  let P := b.experiment O q (fun _ => m) μ₀ hq
  let F := fun z : Physical A => packet p z.1.1
  have hF : MeasurePreserving F P ν := hf.comp (b.scales O q hq (fun _ => m) μ₀)
  let K := condDistrib id F P
  have hk : ν ⊗ₘ K = P.map (fun z => (F z,z)) := by
    rw [← hF.map_eq]
    exact compProd_map_condDistrib hF.measurable.aemeasurable measurable_id.aemeasurable
  have hproj : ν ⊗ₘ K.map Prod.snd = P.map (projected (packet p)) := by
    rw [Measure.compProd_map measurable_snd,hk,Measure.map_map (measurable_id.prodMap measurable_snd)
      (show Measurable (fun z => (F z,z)) from hF.measurable.prodMk measurable_id)]
    rfl
  refine ⟨K,inferInstance,hk,?_,?_,?_⟩
  · intro hsum
    obtain ⟨u,hu,he⟩ := asReading p hcap
    let e : RowModel m q I κ := ⟨b,O,hq,l,sparseResets r,u,C,hu,|B|+l.H⟩
    have hB : 0 ≤ e.B := add_nonneg (abs_nonneg B) l.H_nonneg
    have hμ : ∀ᵐ z ∂μ₀, z ∈ Set.Icc (-(e.B-e.l.H)) (e.B-e.l.H) := by
      filter_upwards [hw] with z hz
      change z ∈ Set.Icc (-(|B|+l.H-l.H)) (|B|+l.H-l.H)
      rw [add_sub_cancel_right]
      exact abs_le.mp (hz.trans (le_abs_self _))
    obtain ⟨_,Q,hQ,heq,ha⟩ := e.physical_convergence μ₀ (r:=r) rfl hB hf₀ hμ m₀ v χ hσ
      hmean hinfo hvar hdisp hγ hM hupper hd hχ hg' hsum ν (packet p) hf (respects p e he)
    filter_upwards [Kernel.ae_eq_of_compProd_eq (hproj.trans heq.symm),ha] with w h1 h2
    rw [Kernel.map_apply _ measurable_snd] at h1
    rw [h1]
    exact h2
  · intro hdv
    constructor
    · obtain ⟨Q,hQ,heq,ha⟩ := b.physical_divergence O μ₀ l r hq hw m₀ v χ hσ hmean
        hinfo hvar hdisp hγ hM hupper hd hχ hg' hdv hΓ hC hm hs hf
      filter_upwards [Kernel.ae_eq_of_compProd_eq (hproj.trans heq.symm),ha] with w h1 h2
      rw [Kernel.map_apply _ measurable_snd] at h1
      rw [h1]
      exact h2
    intro hsq
    have hi : 0 ≤ m₀ := hinfo ▸ info_nonnegative b
    have hp : 0 < m₀ := by
      by_contra! hh
      have he := hγ.trans_lt hχ
      apply hdv
      apply subcritical_mass r O v hi hσ he
      filter_upwards with t
      rw [sub_self,zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg hh (Nat.cast_nonneg _)
    have hn := rows_distinct b (hinfo.trans_gt hp)
    obtain ⟨Q,L,hQ,hL,heq,ha⟩ := bin_tail_equality b O μ₀ l r hq hw m₀ v χ hσ hmean hinfo
      hvar hdisp hγ hM hupper hd hχ hg' hdv p hΓ hC hm hs hf hn hsq
    refine ⟨L,hL,?_⟩
    filter_upwards [Kernel.ae_eq_of_compProd_eq (hk.trans heq.symm),ha] with w h1 h2
    rw [h1]
    obtain ⟨_,hden,hlim,hu,hd'⟩ := h2
    refine ⟨hden,hlim,?_,?_⟩
    · intro U hU
      obtain ⟨E,hE,he⟩ := hu U hU
      refine ⟨log ⁻¹' E,hE.preimage measurable_log,?_⟩
      simpa only [Set.mem_preimage,Real.log_exp] using he
    intro E hE
    exact hd' (exp ⁻¹' E) (hE.preimage measurable_exp)
  exact fun h => nonsummable_widths p b O μ₀ l r hq hC (capped p hcap) h hf hk

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.FullClock
open scoped Classical
open SequenceLaw FilterChain RowModel Rows
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [StandardBorelSpace A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

open Endpoint Observer Recovery
set_option maxHeartbeats 2000000 in
include l in
theorem full_classification (r : Resets)
    {B : ℝ} (hw : ∀ᵐ w ∂μ₀, |w| ≤ B)
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (hinfo : (∫ t, t ∂infoLaw b (weights b)) = m₀)
    (hvar : (∫ x, (log x - χ)^2 ∂m) = σ^2)
    (hdisp : (∫ y, (y-m₀)^2 ∂infoLaw b (weights b)) = v)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hupper : ∀ y, log (1/b.ref.real {y}) ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hχ : γ < χ) (hg' : ∀ j : ℕ, r.g j ≤ γ*j)
    {κ : Type*} [MeasurableSpace κ] [StandardBorelSpace κ] (p : ℕ → Binning m κ)
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    {Γ C : ℝ} (hΓ : χ < Γ) (hC : 0 < C) (hm : Monotone (r.g ∘ r.s))
    (hs : Observer.Reports r (packet p) l.a l.d Γ C)
    (hf : MeasurePreserving (packet p) (Measure.infinitePi fun _ : ℕ => m) ν)
    (hcap : finiteResets p r C) (hf₀ : ∀ j, 0 ≤ r.g j) :
    ∃ K : Kernel (ℕ → κ) (Physical A), IsMarkovKernel K ∧
      ν ⊗ₘ K = (b.experiment Set.univ (fun _ => b.ref) (fun _ => m) μ₀ (fun _ _ => rfl)).map (fun z => (packet p z.1.1,z)) ∧
      classified r p (fun _ => b.ref) ν K (FullClock.passes r m₀ v χ σ) := by

  have hi : 0 ≤ m₀ := (info_nonnegative b).trans_eq hinfo
  have hv : 0 ≤ v := (integral_nonneg (μ:=infoLaw b (weights b))
    (fun y => sq_nonneg (y-m₀))).trans_eq hdisp
  rw [propext (passes_iff r hi hv hσ hγ hχ hg')]
  exact masked_classification b Set.univ μ₀ l r (fun _ _ => rfl) hw m₀ v χ hσ hmean hinfo
    hvar hdisp hγ hM hupper hd hχ hg' p hΓ hC hm hs hf hcap hf₀

end Irregular.FullClock
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.FullClock
open scoped Classical
open SequenceLaw FilterChain RowModel Rows
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [StandardBorelSpace A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

open Endpoint Observer Recovery
set_option maxHeartbeats 2000000 in
include l in
theorem positive_classification (r : Resets) (hq : ∀ j ∈ Set.Ici 1, q j = b.ref)
    {B : ℝ} (hw : ∀ᵐ w ∂μ₀, |w| ≤ B)
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (hinfo : (∫ t, t ∂infoLaw b (weights b)) = m₀)
    (hvar : (∫ x, (log x - χ)^2 ∂m) = σ^2)
    (hdisp : (∫ y, (y-m₀)^2 ∂infoLaw b (weights b)) = v)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hupper : ∀ y, log (1/b.ref.real {y}) ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hχ : γ < χ) (hg' : ∀ j : ℕ, r.g j ≤ γ*j)
    {κ : Type*} [MeasurableSpace κ] [StandardBorelSpace κ] (p : ℕ → Binning m κ)
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    {Γ C : ℝ} (hΓ : χ < Γ) (hC : 0 < C) (hm : Monotone (r.g ∘ r.s))
    (hs : Observer.Reports r (packet p) l.a l.d Γ C)
    (hf : MeasurePreserving (packet p) (Measure.infinitePi fun _ : ℕ => m) ν)
    (hcap : finiteResets p r C) (hf₀ : ∀ j, 0 ≤ r.g j) :
    ∃ K : Kernel (ℕ → κ) (Physical A), IsMarkovKernel K ∧
      ν ⊗ₘ K = (b.experiment (Set.Ici 1) q (fun _ => m) μ₀ hq).map (fun z => (packet p z.1.1,z)) ∧
      classified r p q ν K (FullClock.passes r m₀ v χ σ) := by

  have hi : 0 ≤ m₀ := (info_nonnegative b).trans_eq hinfo
  have hv : 0 ≤ v := (integral_nonneg (μ:=infoLaw b (weights b))
    (fun y => sq_nonneg (y-m₀))).trans_eq hdisp
  rw [propext (passes_iff r hi hv hσ hγ hχ hg')]
  have ho : observationCount Set.univ = observationCount (Set.Ici 1) := by
    funext n
    unfold observationCount
    congr 1
    ext j
    simp only [mem_filter,mem_Icc,Set.mem_univ,Set.mem_Ici]
    tauto
  have he : maskedMass r Set.univ m₀ v χ σ = maskedMass r (Set.Ici 1) m₀ v χ σ := by
    funext u
    rw [maskedMass,maskedMass,ho]
  rw [he]
  exact masked_classification b (Set.Ici 1) μ₀ l r hq hw m₀ v χ hσ hmean hinfo
    hvar hdisp hγ hM hupper hd hχ hg' p hΓ hC hm hs hf hcap hf₀

end Irregular.FullClock
end
end
#print axioms Irregular.FullClock.slope_tail
#print axioms Irregular.FullClock.upper_increments
#print axioms Irregular.FullClock.end_ge
#print axioms Irregular.FullClock.end_eq
#print axioms Irregular.FullClock.rising
#print axioms Irregular.FullClock.rent
#print axioms Irregular.FullClock.raw_eq
#print axioms Irregular.FullClock.dominates
#print axioms Irregular.FullClock.full_of_end
#print axioms Irregular.FullClock.strip
#print axioms Irregular.FullClock.relaxed_sum
#print axioms Irregular.FullClock.last_mem
#print axioms Irregular.FullClock.endpoint_inj
#print axioms Irregular.FullClock.lower
#print axioms Irregular.FullClock.clip_tail
#print axioms Irregular.FullClock.bad_sum
#print axioms Irregular.FullClock.restricted
#print axioms Irregular.FullClock.end_of_full
#print axioms Irregular.FullClock.supercritical_iff
#print axioms Irregular.FullClock.subcritical
#print axioms Irregular.FullClock.motion_eq
#print axioms Irregular.FullClock.critMass_eq
#print axioms Irregular.FullClock.calm_sum
#print axioms Irregular.FullClock.last_mono
#print axioms Irregular.FullClock.motion_cross
#print axioms Irregular.FullClock.gauss_window
#print axioms Irregular.FullClock.band_sum
#print axioms Irregular.FullClock.err_small
#print axioms Irregular.FullClock.err_ge
#print axioms Irregular.FullClock.deficit_leak
#print axioms Irregular.FullClock.calm_motion
#print axioms Irregular.FullClock.price
#print axioms Irregular.FullClock.price_upper
#print axioms Irregular.FullClock.price_lower
#print axioms Irregular.FullClock.crossing
#print axioms Irregular.FullClock.terminal_lower
#print axioms Irregular.FullClock.start_bound
#print axioms Irregular.FullClock.shrink
#print axioms Irregular.FullClock.risk_sum
#print axioms Irregular.FullClock.crit_of_end
#print axioms Irregular.FullClock.high_sum
#print axioms Irregular.FullClock.critical_iff
#print axioms Irregular.FullClock.passes_iff
#print axioms Irregular.FullClock.info_nonnegative
#print axioms Irregular.FullClock.rows_distinct
#print axioms Irregular.FullClock.capped
#print axioms Irregular.FullClock.asReading
#print axioms Irregular.FullClock.respects
#print axioms Irregular.FullClock.masked_classification
#print axioms Irregular.FullClock.full_classification
#print axioms Irregular.FullClock.positive_classification
