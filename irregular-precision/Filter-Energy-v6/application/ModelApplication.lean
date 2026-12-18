import ChainAC
import ChainTail
import HistoryEnergy
import ResetBlocks
import RestartApplication
import SeedApplication
import GaussianApplication
import RawApplication
import PhysicalApplication

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

structure BandLaw (m : Measure ℝ) where
  a : ℝ
  d : ℝ
  M : ℝ
  ρ : ℝ → ℝ
  ha : 0 < a
  had : a ≤ d
  hr : Measurable ρ
  hi : Integrable ρ
  hb : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ M
  hs : ∀ x, x ∉ Set.Icc a d → ρ x = 0
  hm : m = volume.withDensity (fun x => ENNReal.ofReal (ρ x))

namespace BandLaw
variable {m : Measure ℝ} (l : BandLaw m)

theorem height : 0 ≤ l.M := (l.hb 0).1.trans (l.hb 0).2

theorem support : ∀ᵐ x ∂m, x ∈ Set.Icc l.a l.d := by
  apply (congrArg (fun ν : Measure ℝ => ∀ᵐ x ∂ν, x ∈ Set.Icc l.a l.d) l.hm).mpr
  rw [ae_withDensity_iff l.hr.ennreal_ofReal]
  filter_upwards with x h
  exact Classical.byContradiction fun hn => h (by rw [l.hs x hn,ENNReal.ofReal_zero])

theorem restricted :
    m = (volume.restrict (Set.Ioc l.a l.d)).withDensity (fun x => ENNReal.ofReal (l.ρ x)) := by
  rw [restrict_Ioc_eq_restrict_Icc,← restrict_withDensity measurableSet_Icc,← l.hm]
  exact (Measure.restrict_eq_self_of_ae_mem l.support).symm

theorem weight {s : Set ℝ} (hs : MeasurableSet s) : m.real s = ∫ x in s, l.ρ x := by
  conv_lhs => rw [Measure.real,l.hm]
  rw [withDensity_apply _ hs,← ofReal_integral_eq_lintegral_ofReal
    l.hi.integrableOn (ae_of_all _ (fun x => (l.hb x).1))]
  exact ENNReal.toReal_ofReal (integral_nonneg fun x => (l.hb x).1)

def H := max |log l.a| |log l.d|

theorem H_nonneg : 0 ≤ l.H := (abs_nonneg _).trans (le_max_left _ _)

theorem positive : ∀ᵐ x ∂m, 0 < x ∧ |log x| ≤ l.H := by
  filter_upwards [l.support] with x h
  have ha := l.ha.trans_le h.1
  refine ⟨ha,abs_le.mpr ⟨?_,?_⟩⟩
  · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (log_le_log l.ha h.1))
  exact (log_le_log ha h.2).trans ((le_abs_self _).trans (le_max_right _ _))

variable [IsProbabilityMeasure m]

theorem unit : (∫ x, l.ρ x) = 1 := by
  simpa using (l.weight MeasurableSet.univ).symm

def report {κ : Type*} (r : Reading m κ) : Report m κ where
  readout := r
  a := l.a
  b := l.d
  ψ := l.ρ
  ha := l.ha
  hp := l.hr
  hi := l.hi
  hn := fun x => (l.hb x).1
  hs := l.hs
  hm := l.hm

end BandLaw
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular.FilterChain
open scoped Classical
variable (J : Set ℕ) (H : ℝ)

theorem location_measurable (j : ℕ) :
    Measurable (fun z : Scales × ℝ => location J H z.1 z.2 j) := by
  by_cases h : j ∈ J
  · simp only [location,ite_eq_left h]
    exact Real.measurable_exp.comp (((visible_measurable J H j).comp measurable_fst).add measurable_snd)
  simp only [location,ite_eq_right h]
  exact (Real.measurable_exp.comp
    (((visible_measurable J H (j-1)).comp measurable_fst).add measurable_snd)).mul
    ((measurable_pi_apply j).comp measurable_fst)

theorem location_past (j : ℕ) :
    UsesThrough j (fun x u => location J H x u j) := by
  intro x x' h
  funext u
  have h₀ := visible_past J H j x x' h
  have h₁ := visible_past J H (j-1) x x' (fun i hi => h i (by omega))
  change location J H x u j = location J H x' u j
  dsimp only at h₀ h₁
  unfold location
  rw [h₀,h₁,h j le_rfl]

theorem location_reset {t : ℕ} (ht : t+1 ∈ J) (x : Scales) (u : ℝ) :
    location J H x u (t+1) = exp (visibleSum J H x t+u) := by
  rw [location,ite_eq_left ht]
  simp only [visibleSum,sum_Icc_succ_top (Nat.succ_pos t),ite_eq_left ht,add_zero]

theorem location_open {t : ℕ} (ht : t+1 ∉ J) (x : Scales) (u : ℝ) :
    location J H x u (t+1) = exp (visibleSum J H x t+u)*x (t+1) := by
  rw [location,ite_eq_right ht,Nat.add_sub_cancel]

end Irregular.FilterChain
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
open scoped Classical
variable {A I : Type*} [MeasurableSpace A]
  [Fintype I]
namespace Rows
open FilterChain ProbabilityTheory
variable (b : Rows I A) (O : Set ℕ)

def column (u : Bool) (y : A) (i : I) := if u then (b.W i).real {y} else 1
def mass (u : Bool) (y : A) := if u then b.ref.real {y} else 1

theorem cuts (i : I) (_ : i ∈ (univ : Finset I)) :
    0 ≤ b.left i ∧ b.left i ≤ b.right i ∧ b.right i ≤ 1 :=
  ⟨(b.endpoints i).1, (b.endpoints i).2.1.le, (b.endpoints i).2.2⟩

theorem mass_pos (u : Bool) (y : A) : 0 < b.mass u y := by
  cases u
  · exact zero_lt_one
  exact b.positive_real y

theorem average (u : Bool) (y : A) :
    ∑ i, (b.right i-b.left i)*b.column u y i = b.mass u y := by
  cases u
  · simpa [column,mass] using partition_length b.partition b.cuts
  exact (b.mixture y).symm

def cost (M : ℝ) (u : Bool) (y : A) :=
  modeCost (∑ i, ‖channelCenter (b.column u y) (b.mass u y) i‖ / π) M

def height (u : Bool) (y : A) :=
  ∑ i, ‖channelCenter (b.column u y) (b.mass u y) i‖

theorem column_step (j : ℕ) (t : ℝ) (y : A) :
    b.column (decide (j ∈ O)) y (b.label (Int.fract t)) / b.mass (decide (j ∈ O)) y =
      b.step O j t y := by
  by_cases h : j ∈ O <;> simp [step,ratio,row,column,mass,h]

theorem oscillation {a d : ℝ} (ha : 0 < a) (had : a ≤ d)
    {ρ : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hr : Measurable ρ)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioc a d), 0 ≤ ρ x ∧ ρ x ≤ M)
    (j : ℕ) (y : A) :
    OscillationBound a d ρ (fun v => ((b.step O j v y - 1 : ℝ) : ℂ))
      (b.cost M (decide (j ∈ O)) y) := by
  have h := label_oscillation ha had hm hr hb b.partition b.cuts
    (b.column (decide (j ∈ O)) y) (b.mass_pos _ _) (b.average _ _)
  simp only [b.column_step O j] at h
  exact h

theorem fresh {a d : ℝ} (ha : 0 < a) (had : a ≤ d)
    {ρ ψ : ℝ → ℝ} {M N : ℝ}
    (hr : Measurable ρ) (hr' : Integrable ρ)
    (hrb : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ M) (hr₁ : (∫ x, ρ x) = 1)
    (hp : Measurable ψ) (hp' : Integrable ψ)
    (hpb : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ N) (hp₁ : (∫ x, ψ x) = 1)
    (hps : ∀ x, x ∉ Set.Icc a d → ψ x = 0)
    {κ : Type*} (T : Finset κ) (B : κ → Set ℝ)
    (hB : ∀ i ∈ T, MeasurableSet (B i)) (hd : Set.PairwiseDisjoint (↑T) B)
    {c G : ℝ} (hcard : (T.card:ℝ) ≤ c * exp G)
    (L : ℝ) (j : ℕ) (y : A) :
    FreshBound a d ρ ψ T B (fun v => ((b.step O j v y - 1 : ℝ) : ℂ)) L G
      (max (b.cost M (decide (j ∈ O)) y*c*(d*N)*exp L) ((b.height (decide (j ∈ O)) y)^2)) := by
  have h := channel_fresh_bound ha had hr hr' hrb hr₁ hp hp' hpb hp₁ hps
    b.partition b.cuts (b.column (decide (j ∈ O)) y) (b.mass_pos _ _) (b.average _ _)
    T B hB hd hcard L
  dsimp only at h
  simp only [b.column_step O j] at h
  exact h

end Rows
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
open scoped Classical
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Fintype I]
namespace Rows
open FilterChain ProbabilityTheory
variable (b : Rows I A) (O : Set ℕ)

def ceiling (f : Bool → A → ℝ) := ∑ z : Bool × A, |f z.1 z.2|

omit [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem ceiling_le (f : Bool → A → ℝ) (u : Bool) (y : A) : f u y ≤ ceiling f :=
  (le_abs_self _).trans (Finset.single_le_sum
    (f:=fun z : Bool × A => |f z.1 z.2|) (fun _ _ => abs_nonneg _) (mem_univ (u,y)))

omit [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem ceiling_nonneg (f : Bool → A → ℝ) : 0 ≤ ceiling f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

def peak := 1 + ∑ y : A, 1 / b.ref.real {y}

omit [MeasurableSingletonClass A] in
theorem peak_one : 1 ≤ b.peak :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one measureReal_nonneg)

omit [MeasurableSingletonClass A] in
theorem step_peak (j : ℕ) (v : ℝ) (y : A) : b.step O j v y ≤ b.peak := by
  unfold step
  split
  · apply (div_le_div_of_nonneg_right measureReal_le_one (b.positive_real y).le).trans
    have h := Finset.single_le_sum (f:=fun y => 1/b.ref.real {y})
      (fun _ _ => div_nonneg zero_le_one measureReal_nonneg) (mem_univ y)
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  exact b.peak_one

omit [MeasurableSingletonClass A] in
theorem centered (j : ℕ) (y : A) (v : ℝ) : |b.step O j v y - 1| ≤ b.peak := by
  have h := b.step_nonneg O j v y
  have h' := b.step_peak O j v y
  have h'' := b.peak_one
  exact abs_le.mpr (by constructor <;> linarith)

theorem step_joint (j : ℕ) : Measurable fun z : ℝ × A => b.step O j z.1 z.2 := by
  by_cases hj : j ∈ O
  · simp only [step,ite_eq_left hj]
    exact b.ratio_measurable
  simp only [step,ite_eq_right hj]
  exact measurable_const

omit [MeasurableSingletonClass A] in
theorem uniform_oscillation {a d : ℝ} (ha : 0 < a) (had : a ≤ d)
    {ρ : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hr : Measurable ρ)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioc a d), 0 ≤ ρ x ∧ ρ x ≤ M)
    (j : ℕ) (y : A) :
    OscillationBound a d ρ (fun v => ((b.step O j v y - 1 : ℝ) : ℂ))
      (ceiling (b.cost M)) := by
  refine ⟨ceiling_nonneg _,fun L s F hf hi hs => ?_⟩
  obtain ⟨hu,hv,hw⟩ := (b.oscillation O ha had hm hr hb j y).2 L s F hf hi hs
  refine ⟨hu,hv,hw.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ceiling_le _ _ _) (exp_pos _).le) (exp_pos _).le)
      (integral_nonneg fun _ => sq_nonneg _)

variable {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]

set_option maxHeartbeats 800000 in
def test {ι : Type*} {t : ℕ} (r : Option (Reading (p (t+1)) ι))
    {a d : ℝ} (ha : 0 < a) (had : a ≤ d) {ρ : ℝ → ℝ} {M : ℝ}
    (hm : 0 ≤ M) (hr : Measurable ρ) (hb : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ M)
    (hp : p (t+1) = (volume.restrict (Set.Ioc a d)).withDensity
      (fun x => ENNReal.ofReal (ρ x))) : FilterChain.Test p q ι t where
  b := r
  W := fun y v => b.step O (t+1) v y
  a := a
  c := d
  D := ceiling (b.cost M)
  ρ := ρ
  hd := ceiling_nonneg _
  ha := ha
  hr := hr
  hn := fun x => (hb x).1
  hm := hp
  hw := by
    change Measurable (fun z : A × ℝ => b.step O (t+1) z.2 z.1)
    have h : Measurable (Prod.swap : A × ℝ → ℝ × A) := measurable_swap
    exact ((b.step_joint O (t+1)).comp h : Measurable ((fun z : ℝ × A => b.step O (t+1) z.1 z.2) ∘ Prod.swap))
  ho := ae_of_all _ (fun y => b.uniform_oscillation O ha had hm hr (ae_of_all _ hb) (t+1) y)

end Rows
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
open scoped Classical
namespace Rows
open FilterChain
variable {A I κ : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Fintype I] (b : Rows I A) (O : Set ℕ)
  {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
  (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]

def freshPrice (c R : ℝ) (u : Bool) (y : A) :=
  max (b.cost l.M u y*c*(l.d*l.M)*exp R) ((b.height u y)^2)

omit [MeasurableSingletonClass A] [IsProbabilityMeasure m] in
theorem fresh_total (c R : ℝ) (j : ℕ) :
    (∑ y, (q j).real {y} * b.freshPrice l c R (decide (j ∈ O)) y) ≤
      (Fintype.card A:ℝ) * ceiling (b.freshPrice l c R) := by
  have h (y : A) : 0 ≤ b.freshPrice l c R (decide (j ∈ O)) y :=
    (sq_nonneg _).trans (le_max_right _ _)
  calc
    _ ≤ ∑ _y : A, ceiling (b.freshPrice l c R) := by
      refine sum_le_sum fun y _ => ?_
      exact (mul_le_of_le_one_left (h y) measureReal_le_one).trans (ceiling_le _ _ _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

set_option maxHeartbeats 1000000 in
def block (hq : ∀ j ∈ O, q j = b.ref) (r : Reading m κ)
    (J : Set ℕ) {s n : ℕ} (hsn : s ≤ n) (hJ : ∀ t ∈ Ico s n, t+1 ∉ J)
    (R G c : ℝ) (hcard : (r.T.card:ℝ) ≤ c * exp G) :
    FilterBlock (fun _ => m) q κ s n R l.H where
  hsn := hsn
  L := fun x u j => b.step O j (location J l.H x u j)
  V := visibleSum J l.H
  G := G
  D₀ := b.peak
  M := (Fintype.card A:ℝ) * ceiling (b.freshPrice l c R)
  hM₀ := mul_nonneg (Nat.cast_nonneg _) (ceiling_nonneg _)
  K := fun x => (l.report r).kernel (x (n+1))
  hk := fun x => ((l.report r).kernel_facts (x (n+1))).2.2.1
  hk₁ := fun x => ((l.report r).kernel_facts (x (n+1))).2.2.2
  hk₂ := by
    obtain ⟨_,h⟩ := (l.report r).kernel_energy l.had l.height (fun x => (l.hb x).2)
    exact fun x => (h (x (n+1))).1
  hkm := by
    have h : Measurable (fun z : Scales × ℝ => (z.1 (n+1),z.2)) := by fun_prop
    exact (l.report r).kernel_joint.comp h
  hkn := fun x => ((l.report r).kernel_facts (x (n+1))).2.1
  hks := fun x => (l.report r).support_bin (x (n+1))
  S := univ
  hs := fun _ _ => ae_of_all _ mem_univ
  T := r.T
  D := fun i => {x | r.g x = i}
  g := r.g
  hg := ae_of_all _ r.hg
  ht := r.ht
  a := l.a
  b := l.d
  ρ := fun _ => l.ρ
  ψ := l.ρ
  hd := fun i hi => l.weight (r.ht i hi)
  hK := fun _ => rfl
  hr := fun _ _ => l.hr
  hrn := fun _ _ x => (l.hb x).1
  hrp := fun _ _ => l.restricted
  W := fun t y v => b.step O (t+1) v y
  U := fun t => b.freshPrice l c R (decide (t+1 ∈ O))
  hw := by
    intro x t ht u y
    rw [location_open J l.H (hJ t ht)]
  hc := by
    intro t _ y _
    refine b.fresh O l.ha l.had l.hr l.hi l.hb l.unit l.hr l.hi l.hb l.unit l.hs
      r.T (fun i => {x | r.g x = i}) r.ht ?_ hcard R (t+1) y
    intro i _ j _ hij
    exact Set.disjoint_left.mpr (fun _ hi hj =>
      hij (Eq.trans (Eq.symm hi) hj))
  hM := fun t _ => b.fresh_total O l q c R (t+1)
  hv := visible_measurable J l.H
  hl := by
    intro j
    have h : Measurable fun z : (Scales × ℝ) × A => (location J l.H z.1.1 z.1.2 j,z.2) :=
      ((location_measurable J l.H j).comp measurable_fst).prodMk measurable_snd
    exact (b.step_joint O j).comp h
  hn := fun _ _ j _ y => ⟨b.step_nonneg O j _ y,b.step_peak O j _ y⟩
  hi := fun _ _ _ _ => Integrable.of_finite
  hm := fun _ _ j _ => (b.step_mean O q hq j _).le
  hscale := fun j _ => visible_past J l.H j
  hlaw := by
    intro j _ x x' h
    funext u
    have he := congrFun (location_past J l.H j x x' h) u
    dsimp only at he ⊢
    rw [he]

end Rows
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
open scoped Classical
open FilterChain
variable {A I κ : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]

structure RowModel (m : Measure ℝ) [IsProbabilityMeasure m]
    (q : ℕ → Measure A) [∀ j, IsProbabilityMeasure (q j)] (I κ : Type*) [Fintype I] where
  b : Rows I A
  O : Set ℕ
  hq : ∀ j ∈ O, q j = b.ref
  l : BandLaw m
  r : Resets
  readout : ℕ → Reading m κ
  c : ℝ
  card : ∀ j, ((readout j).T.card:ℝ) ≤ c * exp (r.g (r.s j))
  B : ℝ

namespace RowModel
variable (e : RowModel m q I κ)

def radius (j : ℕ) := e.B + (j:ℝ)*e.l.H

omit [MeasurableSingletonClass A] [Fintype A] in
theorem next (j : ℕ) : lastDate e.r j + 1 = e.r.s (j+1) :=
  Nat.sub_add_cancel (block_bounds e.r (j+1)).1

omit [MeasurableSingletonClass A] [Fintype A] in
theorem interior (j t : ℕ) (ht : t ∈ Ico (e.r.s j) (lastDate e.r j)) :
    t+1 ∉ Set.range e.r.s := by
  rintro ⟨i,hi⟩
  obtain ⟨h,h'⟩ := mem_Ico.mp ht
  rcases le_or_gt i j with he|he
  · have := e.r.mono.monotone he
    omega
  have := block_order e.r he
  omega

structure Input (k : ℕ) where
  F : Incoming A (e.r.s k) (e.radius k)
  finite : F.finite (fun _ => m) q

variable {e} {k : ℕ} (z : e.Input k)

def Input.chain : FilterChain (fun _ => m) q κ where
  s := fun i => e.r.s (k+i)
  n := fun i => lastDate e.r (k+i)
  R := fun i => e.radius (k+i)
  C := fun _ => e.l.H
  block := fun i => e.b.block e.O e.l q e.hq (e.readout (k+i+1)) (Set.range e.r.s)
    (block_bounds e.r (k+i)).2 (e.interior (k+i)) (e.radius (k+i)) (e.r.g (e.r.s (k+i+1)))
    e.c (e.card (k+i+1))
  start := fun i => (e.next (k+i)).symm
  width := by
    intro i
    change e.radius (k+i+1) = e.radius (k+i) + e.l.H
    rw [radius,radius,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
  initial := z.F
  finite := z.finite

theorem Input.calibrated : z.chain.Calibrated := by
  intro i x u j _
  exact e.b.step_mean e.O q e.hq j (location (Set.range e.r.s) e.l.H x u j)

def Input.reports : Reports z.chain κ where
  rep := fun i => e.l.report (e.readout (k+i+1))
  kernel := fun _ _ => rfl
  visible := by
    intro i j _ x a b _
    have hj : z.chain.n j + 1 ∈ Set.range e.r.s := ⟨k+j+1,(e.next (k+j)).symm⟩
    constructor
    · exact (visible_report _ e.l.H hj x a).trans (visible_report _ e.l.H hj x b).symm
    funext u t y
    exact congrArg (fun v => e.b.step e.O t v y)
      ((location_hidden _ hj e.l.H x a u t).trans (location_hidden _ hj e.l.H x b u t).symm)

end RowModel
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
open scoped Classical
open FilterChain
variable {A I κ : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]

namespace RowModel
variable {e : RowModel m q I κ} {k : ℕ} (z : e.Input k)

def Input.probe (i t : ℕ) : FilterChain.Test (fun _ => m) q κ t :=
  e.b.test e.O q (p:=fun _ => m) (t:=t)
    (if t < z.chain.n i then none else some (e.readout (k+i+1)))
    e.l.ha e.l.had e.l.height e.l.hr e.l.hb e.l.restricted

theorem Input.response (i t : ℕ) (y : A) (v : ℝ) :
    |(z.probe i t).W y v - 1| ≤ e.b.peak :=
  e.b.centered e.O (t+1) y v

theorem Input.coefficient (i t : ℕ) : (z.probe i t).D = Rows.ceiling (e.b.cost e.l.M) := rfl

set_option maxHeartbeats 500000 in
theorem Input.matches (i t : ℕ) (ht : t ∈ Icc (z.chain.s i) (z.chain.n i)) :
    z.chain.Matches i t (z.probe i t) := by
  refine ⟨⟨e.b.peak,z.response i t⟩,?_⟩
  split
  next h =>
    refine ⟨?_,rfl⟩
    exact ite_eq_left h
  next h =>
    have he : t = lastDate e.r (k+i) := (mem_Icc.mp ht).2.antisymm (le_of_not_gt h)
    refine ⟨e.readout (k+i+1),e.l.ρ,?_,e.l.hr,e.l.hi,fun x => (e.l.hb x).1,e.l.hs,
      e.l.hm,?_,?_⟩
    · exact ite_eq_right h
    · subst t
      intro x
      rfl
    intro x u y
    have hj : t+1 ∈ Set.range e.r.s := ⟨k+i+1,by rw [he,e.next]⟩
    exact congrArg (fun v => e.b.step e.O (t+1) v y)
      (location_reset _ e.l.H hj x u)

variable (e)

def logMax := ∑ z : I × A, |log ((e.b.W z.1).real {z.2} / e.b.ref.real {z.2})|

omit [MeasurableSingletonClass A] in
theorem logMax_nonneg : 0 ≤ e.logMax := sum_nonneg fun _ _ => abs_nonneg _

omit [MeasurableSingletonClass A] in
theorem bounded (j : ℕ) (v : ℝ) (y : A) : |log (e.b.step e.O j v y)| ≤ e.logMax := by
  unfold Rows.step
  split
  · exact single_le_sum
      (f:=fun z : I × A => |log ((e.b.W z.1).real {z.2} / e.b.ref.real {z.2})|)
      (fun _ _ => abs_nonneg _) (mem_univ (e.b.label (Int.fract v),y))
  rw [log_one,abs_zero]
  exact e.logMax_nonneg

variable {e}

theorem Input.cover (hg : ∀ j, 0 ≤ e.r.g j) :
    z.chain.Covers (fun i => classRange (z.chain.n i) e.logMax ((z.chain.n i:ℝ)*e.l.H)) :=
  z.chain.cover_visible (Set.range e.r.s) e.l.H_nonneg e.logMax_nonneg
    (fun i => hg (e.r.s (k+i+1))) (fun _ x u j _ y =>
      e.bounded j (location (Set.range e.r.s) e.l.H x u j) y) (fun _ _ _ _ => rfl)

end RowModel
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
open scoped Classical
open FilterChain
variable {A I κ : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]

namespace RowModel
variable {e : RowModel m q I κ}

structure Assembly (e : RowModel m q I κ) (C : ℝ) where
  input : ∀ k, e.Input k
  seed : ∀ k, (input k).chain.Seed
  limit : ∀ k, Budget (input k).chain κ C
  restart : ∀ k x, (seed (k+1)).g x =
    spread ((e.l.report (e.readout (k+1))).kernel (x (lastDate e.r k+1))) ((seed k).g x)

namespace Assembly
variable {C : ℝ} (d : e.Assembly C)

def family : Restarts (fun _ => m) q κ κ κ C where
  D := fun k => (d.input k).chain
  R := fun k => (d.input k).reports
  b := d.limit
  a := d.seed
  calibrated := fun k => (d.input k).calibrated
  starts := by
    intro k i
    change e.r.s (k+i) = e.r.s (0+(k+i))
    rw [Nat.zero_add]
  ends := by
    intro k i
    change lastDate e.r (k+i) = lastDate e.r (0+(k+i))
    rw [Nat.zero_add]
  scale := fun _ _ => rfl
  likelihood := fun _ _ => rfl
  fee := by
    intro k i
    change e.r.g (e.r.s (k+i+1)) = e.r.g (e.r.s (0+(k+i)+1))
    rw [Nat.zero_add]
  reset := by
    intro k x
    change (d.seed (k+1)).g x =
      spread ((e.l.report (e.readout (0+k+1))).kernel (x (lastDate e.r (0+k)+1))) ((d.seed k).g x)
    rw [Nat.zero_add]
    exact d.restart k x

theorem physical {r : Resets} (h : e.r = sparseResets r) :
    d.family.MatchesRows e.b e.O r e.l.H := by
  constructor
  · intro i
    change e.r.s (0+i) = _
    rw [Nat.zero_add,h]
  · intro i
    change e.r.g (e.r.s (0+i+1)) = _
    rw [Nat.zero_add,← e.next i,h]
    rfl
  · intro i x
    change visibleSum (Set.range e.r.s) e.l.H x = _
    rw [h]
    rfl
  intro i x u j y
  change e.b.step e.O j (location (Set.range e.r.s) e.l.H x u j) y = _
  rw [h]
  rfl

end Assembly
end RowModel
end Irregular
end

#print axioms Irregular.BandLaw.height
#print axioms Irregular.BandLaw.support
#print axioms Irregular.BandLaw.restricted
#print axioms Irregular.BandLaw.weight
#print axioms Irregular.BandLaw.H_nonneg
#print axioms Irregular.BandLaw.positive
#print axioms Irregular.BandLaw.unit
#print axioms Irregular.FilterChain.location_measurable
#print axioms Irregular.FilterChain.location_past
#print axioms Irregular.FilterChain.location_reset
#print axioms Irregular.FilterChain.location_open
#print axioms Irregular.Rows.cuts
#print axioms Irregular.Rows.mass_pos
#print axioms Irregular.Rows.average
#print axioms Irregular.Rows.column_step
#print axioms Irregular.Rows.oscillation
#print axioms Irregular.Rows.fresh
#print axioms Irregular.Rows.ceiling_le
#print axioms Irregular.Rows.ceiling_nonneg
#print axioms Irregular.Rows.peak_one
#print axioms Irregular.Rows.step_peak
#print axioms Irregular.Rows.centered
#print axioms Irregular.Rows.step_joint
#print axioms Irregular.Rows.uniform_oscillation
#print axioms Irregular.Rows.fresh_total
#print axioms Irregular.RowModel.next
#print axioms Irregular.RowModel.interior
#print axioms Irregular.RowModel.Input.calibrated
#print axioms Irregular.RowModel.Input.response
#print axioms Irregular.RowModel.Input.coefficient
#print axioms Irregular.RowModel.Input.matches
#print axioms Irregular.RowModel.logMax_nonneg
#print axioms Irregular.RowModel.bounded
#print axioms Irregular.RowModel.Input.cover
#print axioms Irregular.RowModel.Assembly.physical
