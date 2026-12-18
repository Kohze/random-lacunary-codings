import BlockPartition
import FilterChain
import SparseCount
import StartBound
import RestartApplication
import SeedApplication
import GaussianApplication
import RawApplication
import PhysicalApplication
import ModelApplication

open Real Finset
noncomputable section
namespace Irregular

def PolyCost (f : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ f t) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ, f t ≤ exp (K*log (2+(t:ℝ)))

namespace PolyCost
variable {f g : ℕ → ℝ}

theorem lower (t : ℕ) : log 2 ≤ log (2+(t:ℝ)) :=
  Real.log_le_log (by norm_num) (by simp)

theorem nonneg (t : ℕ) : 0 ≤ log (2+(t:ℝ)) :=
  (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans (lower t)

theorem const {a : ℝ} (h : 0 ≤ a) : PolyCost (fun _ => a) := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨fun _ => h,a/log 2,div_nonneg h h₂.le,fun t => ?_⟩
  have he : a ≤ a/log 2 * log (2+(t:ℝ)) :=
    (div_mul_cancel₀ a h₂.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (lower t) (div_nonneg h h₂.le))
  exact he.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem time : PolyCost (fun t => (t:ℝ)) := by
  refine ⟨fun _ => Nat.cast_nonneg _,1,zero_le_one,fun t => ?_⟩
  rw [one_mul,exp_log (by positivity)]
  exact le_add_of_nonneg_left (by norm_num)

theorem mul (hf : PolyCost f) (hg : PolyCost g) : PolyCost (fun t => f t * g t) := by
  obtain ⟨a,ha,hf'⟩ := hf.2
  obtain ⟨b,hb,hg'⟩ := hg.2
  refine ⟨fun t => mul_nonneg (hf.1 t) (hg.1 t),a+b,add_nonneg ha hb,fun t => ?_⟩
  rw [add_mul,exp_add]
  exact mul_le_mul (hf' t) (hg' t) (hg.1 t) (exp_pos _).le

theorem add (hf : PolyCost f) (hg : PolyCost g) : PolyCost (fun t => f t + g t) := by
  obtain ⟨a,ha,hf'⟩ := hf.2
  obtain ⟨b,hb,hg'⟩ := hg.2
  refine ⟨fun t => add_nonneg (hf.1 t) (hg.1 t),1+max a b,by positivity,fun t => ?_⟩
  have h₁ := (hf' t).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left a b) (nonneg t)))
  have h₂ := (hg' t).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right a b) (nonneg t)))
  rw [add_mul,one_mul,exp_add,exp_log (by positivity)]
  exact (add_le_add h₁ h₂).trans (by rw [← two_mul];gcongr; simp)

theorem exponential {a : ℝ} (h : 0 ≤ a) :
    PolyCost (fun t => exp (a*log (2+(t:ℝ)))) :=
  ⟨fun _ => (exp_pos _).le,a,h,fun _ => le_rfl⟩

end PolyCost

theorem sparse_index (r : Resets) (i t : ℕ) (ht : (sparseResets r).s i ≤ t) :
    (i:ℝ) ≤ sparseRate r * log (2+(t:ℝ)) := by
  classical
  apply le_trans _ (sparse_date_count r t)
  have he : (range i).image (sparseResets r).s ⊆
      (Icc 1 t).filter (fun j => j ∈ hiddenDates r) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(block_bounds _ _).1,
      ((sparseResets r).mono (mem_range.mp hj)).le.trans ht⟩,j,rfl⟩
  have h := card_le_card he
  rw [card_image_of_injective _ (sparseResets r).mono.injective,card_range] at h
  exact Nat.cast_le.mpr h

end Irregular
end

open Real MeasureTheory Finset
noncomputable section
namespace Irregular

theorem PolyCost.square_bound {f : ℕ → ℝ} (hf : PolyCost f) (K : ℝ) :
    ∃ C : ℝ, 3*K^2 ≤ C ∧ ∀ t : ℕ,
      f t ≤ C^2 * exp (C*(log (2+(t:ℝ)))^2) := by
  obtain ⟨a,ha,he⟩ := hf.2
  let C := max (3*K^2) (max 1 (a/log 2))
  have hc : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hca : a/log 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,fun t => (he t).trans ?_⟩
  have h₁ := (div_le_iff₀ (Real.log_pos (show (1:ℝ)<2 by norm_num))).mp hca
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (lower t) (zero_le_one.trans hc))
  apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ hc))
  rw [exp_le_exp,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (nonneg t)

namespace FilterChain
variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    (d : FilterChain p q κ)

theorem assignment :
    ∃ i : ℕ → ℕ, ∀ t ≥ d.s 0, t ∈ Icc (d.s (i t)) (d.n (i t)) := by
  have h (t : ℕ) : ∃ i, d.s 0 ≤ t → t ∈ Icc (d.s i) (d.n i) := by
    by_cases ht : d.s 0 ≤ t
    · have hs : StrictMono d.s := strictMono_nat_of_lt_succ fun i => by
        rw [d.start]
        exact Nat.lt_succ_of_le (d.block i).hsn
      have hn : t ≤ d.n t := (hs.id_le t).trans (d.block t).hsn
      obtain ⟨i,_,hi⟩ := d.block_cover t (mem_Icc.mpr ⟨(d.block t).hsn,le_rfl⟩)
        t (mem_Icc.mpr ⟨ht,hn⟩)
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun hh => (ht hh).elim⟩
  exact Classical.axiomOfChoice h

end FilterChain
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
variable (e : RowModel m q I κ)

def envelope (r : Resets) (t : ℕ) :=
  exp e.B * exp ((sparseRate r*e.l.H)*log (2+(t:ℝ)))

def basePrice := (Fintype.card A:ℝ)*Rows.ceiling (e.b.freshPrice e.l e.c 0)

def priceBound (r : Resets) (t : ℕ) :=
  e.b.peak^2 + (t:ℝ)*(e.basePrice*e.envelope r t)

omit [MeasurableSingletonClass A] [Fintype A] in
theorem envelope_poly (r : Resets) : PolyCost (e.envelope r) :=
  (PolyCost.const (exp_pos e.B).le).mul
    (PolyCost.exponential (mul_nonneg (sparse_rate_pos r).le e.l.H_nonneg))

omit [MeasurableSingletonClass A] in
theorem price_poly (r : Resets) : PolyCost (e.priceBound r) :=
  (PolyCost.const (sq_nonneg _)).add (PolyCost.time.mul
    ((PolyCost.const (mul_nonneg (Nat.cast_nonneg _) (Rows.ceiling_nonneg _))).mul
      (e.envelope_poly r)))

omit [MeasurableSingletonClass A] [Fintype A] in
theorem radius_le {r : Resets} (hr : e.r = sparseResets r)
    (i t : ℕ) (ht : e.r.s i ≤ t) : exp (e.radius i) ≤ e.envelope r t := by
  rw [hr] at ht
  rw [envelope,radius,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply exp_le_exp.mpr
  rw [mul_right_comm (sparseRate r)]
  exact mul_le_mul_of_nonneg_right (sparse_index r i t ht) e.l.H_nonneg

omit [MeasurableSingletonClass A] in
theorem fresh_le {R : ℝ} (hr : 0 ≤ R) :
    (Fintype.card A:ℝ)*Rows.ceiling (e.b.freshPrice e.l e.c R) ≤ e.basePrice * exp R := by
  rw [basePrice,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold Rows.ceiling
  rw [sum_mul]
  refine sum_le_sum fun z _ => ?_
  have hp (x) : 0 ≤ e.b.freshPrice e.l e.c x z.1 z.2 :=
    (sq_nonneg _).trans (le_max_right _ _)
  rw [abs_of_nonneg (hp R),abs_of_nonneg (hp 0)]
  unfold Rows.freshPrice
  rw [exp_zero,mul_one]
  exact max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    ((le_mul_of_one_le_right (sq_nonneg _) (one_le_exp hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le))

variable {e} {k : ℕ} (z : e.Input k)

theorem Input.price_le {r : Resets} (hr : e.r = sparseResets r) (hB : 0 ≤ e.B)
    (i t : ℕ) (ht : z.chain.n i ≤ t) : z.chain.price i ≤ e.priceBound r t := by
  have h : e.r.s (k+i) ≤ t := (z.chain.block i).hsn.trans ht
  have hR : 0 ≤ e.radius (k+i) :=
    add_nonneg hB (mul_nonneg (Nat.cast_nonneg _) e.l.H_nonneg)
  have hm : (z.chain.block i).M ≤ e.basePrice * e.envelope r t :=
    (e.fresh_le hR).trans (mul_le_mul_of_nonneg_left (e.radius_le hr _ _ h)
      (mul_nonneg (Nat.cast_nonneg _) (Rows.ceiling_nonneg _)))
  exact add_le_add (le_refl (e.b.peak^2)) (mul_le_mul
    (Nat.cast_le.mpr ((Nat.sub_le _ _).trans ht)) hm (z.chain.block i).hM₀ (Nat.cast_nonneg _))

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

structure Allowance (e : RowModel m q I κ) (r : Resets) (E : ℝ) where
  K : ℝ
  C : ℝ
  rate : sparseRate r ≤ K
  hc : 3*K^2 ≤ C
  cover : ∀ n t : ℕ, n ≤ t →
    ((classRange n e.logMax ((n:ℝ)*e.l.H)).card:ℝ) ≤ exp (K*log (2+(t:ℝ)))
  price : ∀ t : ℕ, e.priceBound r t ≤ exp (K*log (2+(t:ℝ)))
  test : ∀ t : ℕ, Rows.ceiling (e.b.cost e.l.M)*e.envelope r t*E ≤
    C^2 * exp (C*(log (2+(t:ℝ)))^2)

variable (e : RowModel m q I κ)
omit [MeasurableSingletonClass A] in
theorem allowance (r : Resets) {E : ℝ} (he : 0 ≤ E) : Nonempty (e.Allowance r E) := by
  obtain ⟨a,_,ha⟩ := range_polynomial e.logMax_nonneg e.l.H_nonneg
  obtain ⟨b,_,hb⟩ := (e.price_poly r).2
  let K := max (sparseRate r) (max a b)
  have h := ((PolyCost.const (Rows.ceiling_nonneg (e.b.cost e.l.M))).mul
    (e.envelope_poly r)).mul (PolyCost.const he)
  obtain ⟨C,hc,hh⟩ := h.square_bound K
  refine ⟨K,C,le_max_left _ _,hc,?_,?_,hh⟩
  · intro n t ht
    exact (ha n t ht).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      ((le_max_left a b).trans (le_max_right _ _)) (PolyCost.nonneg _)))
  intro t
  exact (hb t).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((le_max_right a b).trans (le_max_right _ _)) (PolyCost.nonneg _)))

variable {e} {r : Resets} {E : ℝ} (a : e.Allowance r E)
  {k : ℕ} (z : e.Input k)

omit [MeasurableSingletonClass A] in
theorem Allowance.bound (hr : e.r = sparseResets r) (i t : ℕ) (ht : e.r.s i ≤ t)
    {x : ℝ} (hx : 0 ≤ x) (he : x ≤ E) :
    Rows.ceiling (e.b.cost e.l.M) * exp (e.radius i) * x ≤
      a.C^2 * exp (a.C*(log (2+(t:ℝ)))^2) :=
  (mul_le_mul (mul_le_mul_of_nonneg_left (e.radius_le hr _ _ ht) (Rows.ceiling_nonneg _))
    he hx (mul_nonneg (Rows.ceiling_nonneg _) ((exp_pos _).le.trans
      (e.radius_le hr _ _ ht)))).trans (a.test t)

theorem Allowance.budget (hr : e.r = sparseResets r) (hB : 0 ≤ e.B)
    (hg : ∀ j, 0 ≤ e.r.g j)
    (he : z.chain.initial.energy (fun _ => m) q ≤ E) :
    Nonempty (Budget z.chain κ a.C) := by
  obtain ⟨i,hi⟩ := z.chain.assignment
  refine ⟨i,_,a.K,(sparse_rate_pos r).le.trans a.rate,a.hc,z.cover hg,hi,?_,?_,?_,?_⟩
  · intro t ht
    have h : e.r.s (k+i t) ≤ t := (mem_Icc.mp (hi t ht)).1
    rw [hr] at h
    exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans
      ((sparse_index r _ _ h).trans (mul_le_mul_of_nonneg_right a.rate (PolyCost.nonneg _)))
  · intro t ht j hj
    exact a.cover _ _ ((z.chain.block_before hj).le.trans (mem_Icc.mp (hi t ht)).1)
  · intro t ht j hj
    exact (z.price_le hr hB j t ((z.chain.block_before hj).le.trans
      (mem_Icc.mp (hi t ht)).1)).trans (a.price t)
  intro t ht
  refine ⟨z.probe (i t) t,z.matches _ _ (hi t ht),?_⟩
  exact a.bound hr (k+i t) t (mem_Icc.mp (hi t ht)).1 z.chain.initial.energy_nonneg he

end RowModel
end Irregular
end

open MeasureTheory Real
noncomputable section
namespace Irregular

structure OpeningLaw (m : Measure ℝ) [IsProbabilityMeasure m] (s : ℕ) (R E : ℝ) where
  g : Scales → ℝ → ℝ
  joint : Measurable (Function.uncurry g)
  nonneg : ∀ x u, 0 ≤ g x u
  mass : ∀ x, (∫ u, g x u) ≤ 1
  unit : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => m), (∫ u, g x u) = 1
  finite : ∀ x, Integrable (g x)
  square : ∀ x, Integrable (fun u => g x u ^ 2)
  energy : ∀ x, (∫ u, g x u ^ 2) ≤ E
  support : ∀ x u, u ∉ Set.Icc (-R) R → g x u = 0
  past : UsesThrough s g

namespace OpeningLaw
variable {m : Measure ℝ} [IsProbabilityMeasure m] {s t : ℕ} {R E : ℝ}
    (a : OpeningLaw m s R E) {κ : Type*} (l : BandLaw m) (r : Reading m κ)

theorem start (s : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Set.Icc (-R) R) :
    ∃ E : ℝ, 0 ≤ E ∧ ∃ a : OpeningLaw m s (R+l.H) E,
      a.g = (l.report r).smooth (p:=fun _ => m) (s:=s) μ := by
  let v := l.report r
  obtain ⟨E,hE⟩ := v.kernel_energy l.had l.height (fun x => (l.hb x).2)
  have h (x : Scales) := reset_contraction μ (v.kernel_facts (x s)).1 (hE (x s)).1
  have hu := v.smooth_mass (p:=fun _ => m) (s:=s) μ
  refine ⟨E,(integral_nonneg (fun _ => sq_nonneg _)).trans (hE 0).2,
    ⟨v.smooth (p:=fun _ => m) (s:=s) μ,v.smooth_measurable (p:=fun _ => m) (s:=s) μ,
      fun x _ => integral_nonneg fun _ => (v.kernel_facts (x s)).2.1 _,hu.1,hu.2,
      fun x => (reset_mass μ (v.kernel_facts (x s)).1 (v.kernel_facts (x s)).2.2.1).1,
      fun x => (h x).1,fun x => (h x).2.trans (hE _).2,
      fun x => reset_support μ hμ (v.support_bin (x s)),?_⟩,rfl⟩
  intro x x' he
  simp only [Report.smooth,he s le_rfl]

def advance (hst : s ≤ t) : OpeningLaw m t (R+l.H) E := by
  let v := l.report r
  have hu := seed_reset (p:=fun _ => m) (j:=t) v a.joint a.nonneg a.finite a.mass a.unit
  have hs (x : Scales) : Integrable (fun u => spread (v.kernel (x t)) (a.g x) u ^ 2) ∧
      (∫ u, spread (v.kernel (x t)) (a.g x) u ^ 2) ≤ E := by
    obtain ⟨_,he⟩ := v.kernel_energy l.had l.height (fun w => (l.hb w).2)
    obtain ⟨hm,hn,hi,h₁⟩ := v.kernel_facts (x t)
    have hh := spread_square_bound hn hm (he _).1 hi h₁
      (a.joint.comp (measurable_prodMk_left (x:=x))) (a.square x)
    exact ⟨hh.1,hh.2.trans (a.energy x)⟩
  refine ⟨seedReset (p:=fun _ => m) (j:=t) v a.g,hu.1,hu.2.1,hu.2.2.2.1,hu.2.2.2.2,
    hu.2.2.1,fun x => (hs x).1,fun x => (hs x).2,?_,?_⟩
  · intro x z hz
    change (∫ u, v.kernel (x t) (z-u) * a.g x u) = 0
    apply integral_eq_zero_of_ae
    filter_upwards with u
    change v.kernel (x t) (z-u) * a.g x u = 0
    by_cases h : u ∈ Set.Icc (-R) R
    · have hv : z-u ∉ Set.Icc (-l.H) l.H := by
        rintro ⟨h₁,h₂⟩
        exact hz ⟨by linarith [h.1],by linarith [h.2]⟩
      rw [v.support_bin _ _ hv,zero_mul]
    rw [a.support _ _ h,mul_zero]
  intro x x' he
  simp only [seedReset,he t le_rfl,a.past x x' (fun i hi => he i (hi.trans hst))]

end OpeningLaw
end Irregular
end

open MeasureTheory Real
noncomputable section
namespace Irregular.OpeningLaw
variable {A : Type*} [MeasurableSpace A] {m : Measure ℝ} [IsProbabilityMeasure m]
    {s : ℕ} {R E : ℝ} (a : OpeningLaw m s R E)
    (q : ℕ → Measure A) [∀ j, IsProbabilityMeasure (q j)]

def incoming : Incoming A s R where
  f := fun x _ => a.g x
  nonneg := fun x _ => a.nonneg x
  joint := a.joint.comp measurable_fst
  square := fun x _ => a.square x
  support := fun x _ => a.support x
  past := fun _ => a.past
  prior := fun _ _ _ _ => rfl

theorem square_joint :
    Integrable (fun z : Scales × ℝ => a.g z.1 z.2 ^ 2)
      ((Measure.infinitePi (fun _ : ℕ => m)).prod volume) := by
  have hi := a.joint.pow_const 2
  refine (integrable_prod_iff hi.aestronglyMeasurable).mpr
    ⟨ae_of_all _ a.square,?_⟩
  refine (integrable_const E).mono' hi.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖∫ u, ‖a.g x u ^ 2‖‖ ≤ E
  have hnorm (u : ℝ) : ‖a.g x u ^ 2‖ = a.g x u ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
  simp only [hnorm]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact a.energy x

theorem finite_joint : a.incoming.finite (fun _ => m) q :=
  (measurePreserving_fst (μ:=((Measure.infinitePi (fun _ : ℕ => m)).prod (volume : Measure ℝ)))
    (ν:=Measure.infinitePi q)).integrable_comp_of_integrable a.square_joint

theorem energy_bound : a.incoming.energy (fun _ => m) q ≤ E := by
  have h := integral_fun_fst (μ:=(Measure.infinitePi (fun _ : ℕ => m)).prod (volume : Measure ℝ))
    (ν:=Measure.infinitePi q) (fun z => a.g z.1 z.2 ^ 2)
  rw [probReal_univ,one_smul,integral_prod _ a.square_joint] at h
  apply h.trans_le
  have hh := integral_mono a.square_joint.integral_prod_left (integrable_const E)
    (fun x => a.energy x)
  simpa using hh

end Irregular.OpeningLaw
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
open scoped Classical
open FilterChain
variable {A I κ : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]

namespace OpeningLaw
variable {s : ℕ} {R R' E : ℝ} (a : OpeningLaw m s R E)

def resize (h : R = R') : OpeningLaw m s R' E where
  g := a.g
  joint := a.joint
  nonneg := a.nonneg
  mass := a.mass
  unit := a.unit
  finite := a.finite
  square := a.square
  energy := a.energy
  support := by rw [← h]; exact a.support
  past := a.past

end OpeningLaw

namespace RowModel
variable {e : RowModel m q I κ} {E : ℝ}

abbrev AtReset (e : RowModel m q I κ) (E : ℝ) (k : ℕ) :=
  OpeningLaw m (e.r.s k) (e.radius k) E

namespace AtReset
variable (a : e.AtReset E 0)

def run : (k : ℕ) → e.AtReset E k
  | 0 => a
  | k+1 =>
    ((run k).advance e.l (e.readout (k+1)) (e.r.mono (Nat.lt_succ_self k)).le).resize
      (by simp only [radius,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc])

omit [MeasurableSingletonClass A] [Fintype A] in
theorem run_next (k : ℕ) (x : Scales) :
    (run a (k+1)).g x =
      spread ((e.l.report (e.readout (k+1))).kernel (x (lastDate e.r k+1))) ((run a k).g x) := by
  rw [e.next,run]
  rfl

variable {k : ℕ} (v : e.AtReset E k)

def data : e.Input k where
  F := v.incoming
  finite := v.finite_joint q

def normalized : (data v).chain.Seed where
  g := v.g
  joint := v.joint
  nonneg := v.nonneg
  mass := v.mass
  unit := v.unit
  initial := fun _ _ => rfl

variable {r : Resets} (b : e.Allowance r E)

def build (hr : e.r = sparseResets r) (hB : 0 ≤ e.B) (hg : ∀ j, 0 ≤ e.r.g j) (a : e.AtReset E 0) : e.Assembly b.C where
  input := fun k => data (run a k)
  seed := fun k => normalized (run a k)
  limit := fun k => Classical.choice
    (b.budget (data (run a k)) hr hB hg ((run a k).energy_bound q))
  restart := run_next a

end AtReset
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
variable (e : RowModel m q I κ)

set_option maxHeartbeats 700000 in
theorem construct {r : Resets} (hr : e.r = sparseResets r) (hB : 0 ≤ e.B)
    (hg : ∀ j, 0 ≤ e.r.g j)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (hμ : ∀ᵐ u ∂μ₀, u ∈ Set.Icc (-(e.B-e.l.H)) (e.B-e.l.H)) :
    ∃ C : ℝ, ∃ d : e.Assembly C,
      (d.seed 0).g = (e.l.report (e.readout 0)).smooth (p:=fun _ => m) (s:=e.r.s 0) μ₀ ∧
      d.family.StartsBounded e.b.peak := by
  obtain ⟨E,hE,v,hv⟩ := OpeningLaw.start e.l (e.readout 0) (e.r.s 0) μ₀ hμ
  let a : e.AtReset E 0 := v.resize (by simp [radius])
  obtain ⟨b⟩ := e.allowance r hE
  let d := AtReset.build b hr hB hg a
  refine ⟨b.C,d,?_,?_⟩
  · change (AtReset.run a 0).g = _
    rw [AtReset.run]
    exact hv
  intro i
  let t := d.family.date i
  let z := d.input 0
  have ht : t ∈ Icc (z.chain.s i) (z.chain.n i) :=
    mem_Icc.mpr ⟨(z.chain.block i).hsn,le_rfl⟩
  refine ⟨z.probe i t,z.matches i t ht,z.response i t,?_⟩
  have hs : e.r.s i ≤ t := by
    change e.r.s i ≤ lastDate e.r (0+i)
    rw [Nat.zero_add]
    exact (block_bounds _ _).2
  exact b.bound hr i t hs z.chain.initial.energy_nonneg ((AtReset.run a 0).energy_bound q)

variable {e} {C : ℝ} (d : e.Assembly C) {B : Type*} (f : Scales → B)

def Respects (e : RowModel m q I κ) (f : Scales → B) : Prop :=
  ∀ j x v w, (e.readout j).g v = (e.readout j).g w →
    f (Function.update x (e.r.s j) v) = f (Function.update x (e.r.s j) w)

theorem Assembly.side (h : e.Respects f) (k : ℕ) : (d.family.R k).Side f := by
  intro i x v w h'
  change f (Function.update x (lastDate e.r (k+i)+1) v) =
    f (Function.update x (lastDate e.r (k+i)+1) w)
  rw [e.next]
  exact h _ _ _ _ h'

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
open ProbabilityTheory
variable [Nonempty A] (e : RowModel m q I κ)
variable (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (Z : Ω → (Scales × ℝ) × Letters A)
variable {B : Type*} [MeasurableSpace B]

/- The filter construction is internal. A simultaneous endpoint and copy coupling
is still an explicit hypothesis of the physical series implication. -/
set_option maxHeartbeats 800000 in
theorem convergence {r : Resets} (hr : e.r = sparseResets r)
    (hB : 0 ≤ e.B) (hfee : ∀ j, 0 ≤ e.r.g j)
    (hμ : ∀ᵐ u ∂μ₀, u ∈ Set.Icc (-(e.B-e.l.H)) (e.B-e.l.H))
    (hz : MeasurePreserving Z μ (e.b.experiment e.O q (fun _ => m) μ₀ e.hq))
    {X : ℕ → Ω → ℝ} (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (L' U' : ℕ → Ω → ℝ) (E : ℕ → Set Ω)
    (hs : Summable fun j => μ.real (E j))
    (hL : ∀ j : ℕ, 1 ≤ j → j ∈ e.O → ∀ ω ∉ E j,
      log (e.b.ratio (productPhase (Z ω).1.1 (Z ω).1.2 j) ((Z ω).2 j)) = L' j ω)
    (hU : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, |log ((Z ω).1.1 j) - U' j ω| ≤ 1/(j:ℝ)^2)
    (hc : EndpointCoupling μ X L' e.O 0 m₀ (√v))
    (hg : EndpointCoupling μ X U' Set.univ 1 χ σ)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hupper : ∀ y, log (1/e.b.ref.real {y}) ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hχ : γ < χ) (hg' : ∀ j : ℕ, r.g j ≤ γ*j)
    (hsum : Summable (maskedMass r e.O m₀ v χ σ))
    (ν : Measure B) [IsProbabilityMeasure ν]
    (f : Scales → B) (hf : MeasurePreserving f (Measure.infinitePi (fun _ => m)) ν)
    (hside : e.Respects f) :
    (e.b.experiment e.O q (fun _ => m) μ₀ e.hq).map (projected f) ≪ ν.prod (Measure.infinitePi q) ∧
    ∃ Q : Kernel B (Letters A), IsMarkovKernel Q ∧
      ν ⊗ₘ Q = (e.b.experiment e.O q (fun _ => m) μ₀ e.hq).map (projected f) ∧
      ∀ᵐ v ∂ν, conditionalConclusion q (Q v) := by
  obtain ⟨C,d,hstart,hopen⟩ := e.construct hr hB hfee μ₀ hμ
  let a : Report ((fun _ : ℕ => m) ((d.family.D 0).s 0)) κ := e.l.report (e.readout 0)
  have hinit : ∀ x, (d.family.a 0).g x =
      a.smooth (p:=fun _ => m) (s:=(d.family.D 0).s 0) μ₀ x := fun x => congrFun hstart x
  exact (d.physical hr).convergence (η:=κ) (μ₀:=μ₀) (Z:=Z) (a:=a) e.hq
    (fun _ _ => e.l.positive) e.l.H_nonneg hz hm hi hl m₀ v χ hσ L' U' E hs hL hU hc hg
    hγ hM hupper hd hχ hg' hsum hinit
    (zero_le_one.trans e.b.peak_one) hopen ν f hf (d.side f hside) (hside 0)

end RowModel
end Irregular
end

#print axioms Irregular.PolyCost.lower
#print axioms Irregular.PolyCost.nonneg
#print axioms Irregular.PolyCost.const
#print axioms Irregular.PolyCost.time
#print axioms Irregular.PolyCost.mul
#print axioms Irregular.PolyCost.add
#print axioms Irregular.PolyCost.exponential
#print axioms Irregular.sparse_index
#print axioms Irregular.PolyCost.square_bound
#print axioms Irregular.FilterChain.assignment
#print axioms Irregular.RowModel.envelope_poly
#print axioms Irregular.RowModel.price_poly
#print axioms Irregular.RowModel.radius_le
#print axioms Irregular.RowModel.fresh_le
#print axioms Irregular.RowModel.Input.price_le
#print axioms Irregular.RowModel.allowance
#print axioms Irregular.RowModel.Allowance.bound
#print axioms Irregular.RowModel.Allowance.budget
#print axioms Irregular.OpeningLaw.start
#print axioms Irregular.OpeningLaw.square_joint
#print axioms Irregular.OpeningLaw.finite_joint
#print axioms Irregular.OpeningLaw.energy_bound
#print axioms Irregular.RowModel.AtReset.run_next
#print axioms Irregular.RowModel.construct
#print axioms Irregular.RowModel.Assembly.side
#print axioms Irregular.RowModel.convergence
