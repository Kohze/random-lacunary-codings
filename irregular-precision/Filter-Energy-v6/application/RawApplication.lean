import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import PairReset
import ProjectedFilter
import RestartApplication
import SeedApplication
import GaussianApplication

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

theorem first_sum {κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (r : Report m κ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {H : ℝ → ℝ → ℝ} (hh : ∀ v, Measurable (H v)) {B : ℝ} (hb : ∀ v x, |H v x| ≤ B)
    (he : ∀ v w, r.readout.g v = r.readout.g w → H v = H w) :
    (∫ x, (∫ u, H x (u+log x) ∂μ) ∂m) =
      ∫ x, (∫ z, resetAverage μ (r.kernel x) z * H x z) ∂m := by
  let d := r.readout
  let E := fun i => {x | d.g x = i}
  let L := fun x => ∫ u, H x (u+log x) ∂μ
  let R := fun x => ∫ z, resetAverage μ (r.kernel x) z * H x z
  have hpart (i) (hi' : i ∈ d.T) :
      IntegrableOn L (E i) m ∧ IntegrableOn R (E i) m ∧
        (∫ x in E i, L x ∂m) = ∫ x in E i, R x ∂m := by
    rcases (E i).eq_empty_or_nonempty with h|⟨w,hw⟩
    · simp [h]
    have hE : MeasurableSet (E i) := d.ht i hi'
    have hwi : d.g w = i := hw
    let L' := fun x => ∫ u, H w (u+log x) ∂μ
    let c := ∫ z, resetAverage μ (r.kernel w) z * H w z
    have hL : Set.EqOn L L' (E i) := by
      intro x hx
      unfold L L'
      rw [he x w (Eq.trans hx hwi.symm)]
    have hR : Set.EqOn R (fun _ => c) (E i) := by
      intro x hx
      unfold R c Report.kernel
      rw [he x w (Eq.trans hx hwi.symm),show r.readout.g x = r.readout.g w from Eq.trans hx hwi.symm]
    have hmL : Measurable L' := by
      have h : Measurable fun z : ℝ × ℝ => H w (z.2+log z.1) :=
        (hh w).comp (measurable_snd.add (Real.measurable_log.comp measurable_fst))
      exact h.stronglyMeasurable.integral_prod_right'.measurable
    have hiL : Integrable L' m := by
      refine (integrable_const B).mono' hmL.aestronglyMeasurable ?_
      filter_upwards with x
      have h := norm_integral_le_of_norm_le (f:=fun u => H w (u+log x))
        (integrable_const (μ:=μ) B) (ae_of_all _ (fun u => hb w (u+log x)))
      simpa only [integral_const,probReal_univ,one_smul,L'] using h
    refine ⟨hiL.integrableOn.congr_fun hL.symm hE,
      (integrable_const c).integrableOn.congr_fun hR.symm hE,?_⟩
    rw [setIntegral_congr_fun hE hL,setIntegral_congr_fun hE hR,setIntegral_const,smul_eq_mul]
    rw [← hwi]
    exact r.first_fiber μ w (hh w) (hb w)
  have hd : Set.PairwiseDisjoint (↑d.T) E := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hx hy => hij (Eq.trans (Eq.symm hx) hy)
  have hu : (⋃ i ∈ d.T, E i) = Set.univ := by
    apply Set.eq_univ_of_forall
    exact fun x => Set.mem_iUnion₂.mpr ⟨d.g x,d.hg x,rfl⟩
  have h₁ := integral_biUnion_finset d.T d.ht hd (fun i h => (hpart i h).1)
  have h₂ := integral_biUnion_finset d.T d.ht hd (fun i h => (hpart i h).2.1)
  change (∫ x in ⋃ i ∈ d.T, E i, L x ∂m) = _ at h₁
  change (∫ x in ⋃ i ∈ d.T, E i, R x ∂m) = _ at h₂
  rw [hu,setIntegral_univ] at h₁ h₂
  exact h₁.trans ((sum_congr rfl fun i h => (hpart i h).2.2).trans h₂.symm)

end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]


variable {ι : Type*} {j : ℕ}

theorem prior_pair (r : Report (p j) ι) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {G H : Record A → ℝ → ℝ} (hg : FiniteMass G) (hh : BTest H)
    (hk : ∀ w, G w = r.smooth μ w.1)
    (ho : respects j r.readout.g H) :
    (∫ w, pairValue G H w ∂recordLaw p q) =
      ∫ w, (∫ u, pullLog j H w u ∂μ) ∂recordLaw p q := by
  obtain ⟨B,_,hb⟩ := hh.2
  let L := fun w => ∫ u, pullLog j H w u ∂μ
  have hi : Integrable L (recordLaw p q) := by
    refine (integrable_const B).mono' (hh.pull j).1.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with w
    have h := norm_integral_le_of_norm_le (f:=pullLog j H w)
      (integrable_const (μ:=μ) B) (ae_of_all _ (fun u => hb w (u + log (w.1 j))))
    simpa only [integral_const,probReal_univ,one_smul,L] using h
  rw [reroll_int j (pair_value_int hg hh),reroll_int j hi]
  apply integral_congr_ae
  filter_upwards with w
  have h := first_sum r μ (H:=fun x => H (reroll j w x))
    (fun _ => hh.1.comp measurable_prodMk_left) (fun x u => hb _ u) (ho w)
  have hv (x : ℝ) : (reroll j w x).1 j = x := Function.update_self _ _ _
  simp only [pairValue,hk,Report.smooth,L,pullLog,hv]
  exact h.symm

end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
open ProbabilityTheory
variable {ι τ : Type*} {C : ℝ}

namespace Restarts
variable (c : Restarts p q κ ι τ C)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]


def enter (z : Scales × ℝ) := (z.1, z.2+log (z.1 ((c.D 0).s 0)))

theorem enter_measurable : Measurable c.enter := by unfold enter; fun_prop

def prior := ((Measure.infinitePi p).prod μ).map c.enter
instance prior_prob : IsProbabilityMeasure (c.prior μ) :=
  ⟨by rw [prior,Measure.map_apply c.enter_measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

variable [Countable A] [MeasurableSingletonClass A]

def raw := c.prior μ ⊗ₘ (c.b 0).channel (c.calibrated 0)
instance raw_prob : IsProbabilityMeasure (c.raw μ) := by unfold raw;infer_instance

theorem raw_formula {E : Set ((Scales × ℝ) × Letters A)} (he : MeasurableSet E) :
    (c.raw μ).real E =
      ∫ w, (∫ u, pullLog ((c.D 0).s 0) (c.test 0 E) w u ∂μ) ∂recordLaw p q := by
  let _ := (c.b 0).letters_prob (c.calibrated 0)
  have hm := channel_measurable q (c.b 0).letters (c.b 0).signal
    (c.b 0).signal_measurable (c.b 0).signal_nonneg
    ((c.b 0).signal_mean (c.calibrated 0)) (fun _ _ => rfl)
  let H := Function.uncurry (eventTest (c.b 0).letters E)
  have hH : Measurable H := eventTest_measurable _ hm E he
  have hi : Integrable (H ∘ c.enter) ((Measure.infinitePi p).prod μ) := by
    refine (integrable_const (1:ℝ)).mono' (hH.comp c.enter_measurable).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact eventTest_bound _ _ _ _
  have ht : (c.raw μ).real E = ∫ z, H z ∂c.prior μ :=
    channel_event _ (c.b 0).letters hm _ he
  rw [ht,prior,integral_map c.enter_measurable.aemeasurable hH.aestronglyMeasurable]
  change (∫ z, (H ∘ c.enter) z ∂(Measure.infinitePi p).prod μ) = _
  rw [integral_prod _ hi]
  have hh := integral_fun_fst (μ:=Measure.infinitePi p) (ν:=Measure.infinitePi q)
    (fun x => ∫ u, (H ∘ c.enter) (x,u) ∂μ)
  rw [probReal_univ,one_smul] at hh
  exact hh.symm

end Restarts
end FilterChain
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
open ProbabilityTheory
variable {ι τ : Type*} {C : ℝ}

namespace Restarts
variable (c : Restarts p q κ ι τ C)

variable {η : Type*} (r : Report (p ((c.D 0).s 0)) η)

def blind : Prop :=
  ∀ i x a b, r.readout.g a = r.readout.g b →
    ((c.D 0).block i).V (Function.update x ((c.D 0).s 0) a) =
      ((c.D 0).block i).V (Function.update x ((c.D 0).s 0) b) ∧
    ((c.D 0).block i).L (Function.update x ((c.D 0).s 0) a) =
      ((c.D 0).block i).L (Function.update x ((c.D 0).s 0) b)

theorem coord_first (i : ℕ) (x : Scales) (a u : ℝ) :
    (c.D 0).coord i (Function.update x ((c.D 0).s 0) a) u = (c.D 0).coord i x u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hle : (c.D 0).s 0 ≤ (c.D 0).n i := by
      by_cases hi : i = 0
      · subst i;exact ((c.D 0).block 0).hsn
      exact ((c.D 0).block 0).hsn.trans (((c.D 0).block_before (Nat.pos_of_ne_zero hi)).le.trans
        ((c.D 0).block i).hsn)
    simp only [coord,ih,Function.update_of_ne (Nat.ne_of_gt (Nat.lt_succ_of_le hle))]

def firstVisible (E : Set ((Scales × ℝ) × Letters A)) :=
  ∀ x u y a b, r.readout.g a = r.readout.g b →
    (((Function.update x ((c.D 0).s 0) a,u),y) ∈ E ↔
      ((Function.update x ((c.D 0).s 0) b,u),y) ∈ E)

theorem first_test (hb : c.blind r) {E : Set ((Scales × ℝ) × Letters A)}
    (he : c.firstVisible r E) : respects ((c.D 0).s 0) r.readout.g (c.test 0 E) := by
  intro w a b h
  funext u
  have ht : (c.b 0).letters (Function.update w.1 ((c.D 0).s 0) a,u) =
      (c.b 0).letters (Function.update w.1 ((c.D 0).s 0) b,u) := by
    funext k
    have hl := (hb ((c.b 0).i k) w.1 a b h).2
    simp only [Budget.letters,Budget.signal,c.coord_first,hl]
  have hv : {y | ((Function.update w.1 ((c.D 0).s 0) a,u),y) ∈ E} =
      {y | ((Function.update w.1 ((c.D 0).s 0) b,u),y) ∈ E} :=
    Set.ext fun y => he w.1 u y a b h
  simp only [test,eventTest,reroll,hv]
  congr 2

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [Countable A] [MeasurableSingletonClass A]

theorem first_event (hb : c.blind r) (hg : ∀ x, (c.a 0).g x = r.smooth μ x)
    {E : Set ((Scales × ℝ) × Letters A)} (he : MeasurableSet E) (hv : c.firstVisible r E) :
    c.law 0 E = c.raw μ E := by
  have h : (c.law 0).real E = (c.raw μ).real E := by
    rw [c.law_eq 0 he,c.raw_formula μ he]
    exact prior_pair r μ (c.density_mass 0) (c.test_bound 0 he) (fun w => hg w.1)
      (c.first_test r hb hv)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (c.law 0) E),
    ← ENNReal.ofReal_toReal (measure_ne_top (c.raw μ) E)]
  exact congrArg ENNReal.ofReal h

end Restarts
end FilterChain
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
open ProbabilityTheory
variable {ι τ : Type*} {C : ℝ}

namespace Restarts
variable (c : Restarts p q κ ι τ C)

variable {η : Type*} (r : Report (p ((c.D 0).s 0)) η)

open Filter

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [Countable A] [MeasurableSingletonClass A]

theorem first_ae (hb : c.blind r) (hg : ∀ x, (c.a 0).g x = r.smooth μ x)
    {P : (Scales × ℝ) × Letters A → Prop} (he : MeasurableSet {z | P z})
    (hv : c.firstVisible r {z | P z}) (h : ∀ᵐ z ∂c.raw μ, P z) :
    ∀ᵐ z ∂c.law 0, P z := by
  rw [ae_iff] at h ⊢
  change (c.law 0) {z | P z}ᶜ = 0
  rw [c.first_event r μ hb hg he.compl (fun x u y a b ht => not_congr (hv x u y a b ht))]
  exact h

theorem first_project {B : Type*} [MeasurableSpace B] (hb : c.blind r)
    (hg : ∀ x, (c.a 0).g x = r.smooth μ x)
    (f : Scales → B) (hf : Measurable f)
    (hr : ∀ x a b, r.readout.g a = r.readout.g b →
      f (Function.update x ((c.D 0).s 0) a) = f (Function.update x ((c.D 0).s 0) b)) :
    (c.law 0).map (projected f) = (c.raw μ).map (projected f) := by
  have hp : Measurable (projected (A:=A) f) :=
    (hf.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  ext E he
  rw [Measure.map_apply hp he,Measure.map_apply hp he]
  apply c.first_event r μ hb hg (he.preimage hp)
  intro x u y a b h
  simp only [Set.mem_preimage,projected,hr x a b h]

omit [Countable A] [MeasurableSingletonClass A] in
theorem first_safe (hb : c.blind r) :
    c.firstVisible r {z | ∀ᶠ k in atTop, (c.D 0).logSafe
      ((c.D 0).realized (z.1.1,z.2) z.1.2) k ((c.D 0).n k)
      (z.1.1,z.2) ((c.D 0).coord k z.1.1 z.1.2)} := by
  intro x u y a b h
  have hr : (c.D 0).realized (Function.update x ((c.D 0).s 0) a,y) u =
      (c.D 0).realized (Function.update x ((c.D 0).s 0) b,y) u := by
    funext k
    obtain ⟨hv,hl⟩ := hb k x a b h
    simp only [realized,c.coord_first,hv,hl]
  simp only [Set.mem_ofPred_eq,hr]
  apply eventually_congr
  filter_upwards with k
  obtain ⟨hv,hl⟩ := hb k x a b h
  simp only [logSafe,c.coord_first,hv,hl]

end Restarts
end FilterChain
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
open ProbabilityTheory
variable {ι τ : Type*} {C : ℝ}

namespace Restarts
variable (c : Restarts p q κ ι τ C)

open Filter
open scoped Topology
variable [Countable A] [MeasurableSingletonClass A]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {η : Type*} (a : Report (p ((c.D 0).s 0)) η)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]

theorem raw_scales :
    MeasurePreserving (fun z => z.1.1) (c.raw μ₀) (Measure.infinitePi p) := by
  have hf : MeasurePreserving Prod.fst (c.raw μ₀) (c.prior μ₀) :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have hs : MeasurePreserving Prod.fst (c.prior μ₀) (Measure.infinitePi p) := by
    refine ⟨measurable_fst,?_⟩
    rw [prior,Measure.map_map measurable_fst c.enter_measurable]
    exact Measure.fst_prod
  exact hs.comp hf

theorem raw_from_scores (hb : c.blind a)
    (hinit : ∀ x, (c.a 0).g x = a.smooth μ₀ x) (r : Resets) (o : ℕ)
    (Z : Ω → (Scales × ℝ) × Letters A) (hz : MeasurePreserving Z μ (c.raw μ₀))
    (F V : Ω → ℕ → ℝ) {χ : ℝ} (hχ : 0 < χ)
    (ha : ∀ᵐ ω ∂μ, (c.D 0).Aligns r o ((Z ω).1.1,(Z ω).2) (Z ω).1.2 (F ω) (V ω))
    (hs : ∀ᵐ ω ∂μ, safePrefixes r (F ω) (V ω))
    (hv : ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ => V ω t/(t:ℝ)) atTop (𝓝 χ)) :
    c.SafeEventually ∧ (∀ᵐ w ∂recordLaw p q, ∀ᶠ m in atTop,
      (c.date m:ℝ)^(1/3:ℝ) ≤ c.visibleScale m w) := by
  constructor
  · unfold SafeEventually
    apply c.first_ae a μ₀ hb hinit c.safe_meas (c.first_safe a hb)
    rw [← hz.map_eq]
    apply (ae_map_iff hz.measurable.aemeasurable c.safe_meas).mpr
    filter_upwards [ha,hs] with ω h h'
    exact h.safe h'
  have hw : MeasurePreserving Prod.fst (recordLaw p q) (Measure.infinitePi p) :=
    measurePreserving_fst
  have hx := (c.raw_scales μ₀).comp hz
  suffices h : ∀ᵐ x ∂Measure.infinitePi p, ∀ᶠ m in atTop,
      (c.date m:ℝ)^(1/3:ℝ) ≤ ((c.D 0).block m).V x (c.date m) from
    hw.quasiMeasurePreserving.ae h
  rw [← hx.map_eq]
  apply (ae_map_iff hx.measurable.aemeasurable c.grows_meas).mpr
  filter_upwards [ha,hv] with ω h h'
  filter_upwards [c.dates_grow.2.eventually (grows_cubic hχ h')] with m hm
  exact hm.trans_eq (h.scale m (c.date m)
    (mem_Icc.mpr ⟨((c.D 0).block m).hsn,le_rfl⟩)).symm

end Restarts
end FilterChain
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
open ProbabilityTheory
variable {ι τ : Type*} {C : ℝ}

namespace Restarts
variable (c : Restarts p q κ ι τ C)

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {B : Type*} [MeasurableSpace B]
variable {η : Type*} (a : Report (p ((c.D 0).s 0)) η)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]

theorem raw_ac (hb : c.blind a)
    (hinit : ∀ x, (c.a 0).g x = a.smooth μ₀ x)
    {M₀ : ℝ} (hm₀ : 0 ≤ M₀) (ht : c.StartsBounded M₀)
    (hv : ∀ᵐ w ∂recordLaw p q, ∀ᶠ m in Filter.atTop, (c.date m:ℝ)^(1/3:ℝ) ≤ c.visibleScale m w)
    (hs : c.SafeEventually)
    (ν : Measure B) [IsProbabilityMeasure ν]
    (f : Scales → B) (hf : MeasurePreserving f (Measure.infinitePi p) ν)
    (hr : ∀ m, (c.R m).Side f)
    (ha : ∀ x v w, a.readout.g v = a.readout.g w →
      f (Function.update x ((c.D 0).s 0) v) = f (Function.update x ((c.D 0).s 0) w)) :
    (c.raw μ₀).map (projected f) ≪ ν.prod (Measure.infinitePi q) ∧
    ∃ Q : Kernel B (Letters A), IsMarkovKernel Q ∧
      ν ⊗ₘ Q = (c.raw μ₀).map (projected f) ∧
      ∀ᵐ v ∂ν, conditionalConclusion q (Q v) := by
  let T := (c.raw μ₀).map (projected f)
  have hp : Measurable (projected (A:=A) f) :=
    (hf.measurable.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have hT : T.fst = ν := by
    unfold T
    rw [Measure.fst,Measure.map_map measurable_fst hp]
    exact (hf.comp (c.raw_scales μ₀)).map_eq
  have hQ : ν ⊗ₘ T.condKernel = T := by
    exact (congrArg (fun m => m ⊗ₘ T.condKernel) hT.symm).trans (Measure.disintegrate T _)
  have hq := hQ.trans (c.first_project a μ₀ hb hinit f hf.measurable ha).symm
  obtain ⟨hdom,hcond⟩ := c.absolute_continuity hm₀ ht hv hs ν T.condKernel f hf hr hq
  refine ⟨show T ≪ _ by rw [← hQ]; exact hdom,T.condKernel,inferInstance,hQ,?_⟩
  filter_upwards [hcond] with v h
  exact ⟨h.1,h.2,ac_suffix_variation q _ h.1⟩

end Restarts
end FilterChain
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
open ProbabilityTheory
variable {ι τ : Type*} {C : ℝ}

namespace Restarts
variable (c : Restarts p q κ ι τ C)

variable [Countable A] [MeasurableSingletonClass A]
variable {B : Type*} [MeasurableSpace B]

open scoped Classical

variable [Nonempty A] {η : Type*} (a : Report (p ((c.D 0).s 0)) η)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]

theorem raw_thinned_ac (hb : c.blind a) (hinit : ∀ x, (c.a 0).g x = a.smooth μ₀ x) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (r : Resets) (O : Set ℕ) (I v χ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (L L' U U' : ℕ → Ω → ℝ) (E : ℕ → Set Ω)
    (hs : Summable fun j => μ.real (E j))
    (hL : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, L j ω = L' j ω)
    (hA : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, |U j ω - U' j ω| ≤ 1/(j:ℝ)^2)
    (hf : EndpointCoupling μ X L' O 0 I (√v))
    (hg : EndpointCoupling μ X U' Set.univ 1 χ σ)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hx : γ < χ) (hq : ∀ j : ℕ, r.g j ≤ γ*j)
    (hp : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → j ∈ O → L j ω ≤ M)
    (hsum : Summable (maskedMass r O I v χ σ))
    (o : ℕ) (Z : Ω → (Scales × ℝ) × Letters A) (hz : MeasurePreserving Z μ (c.raw μ₀))
    {H : ℝ} (hh : 0 ≤ H)
    (hu : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → |U j ω| ≤ H)
    (hX : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → j ∉ hiddenDates r → log ((Z ω).1.1 j) = U j ω)
    (hstart : ∀ i, (c.D 0).s i = (sparseResets r).s (o+i))
    (hfee : ∀ i, ((c.D 0).block i).G = r.g (lastDate (sparseResets r) (o+i)+1))
    (hscale : ∀ i x, ∀ j ∈ Icc ((c.D 0).s i) ((c.D 0).n i),
      ((c.D 0).block i).V x j = visibleSum (hiddenDates r) H x j)
    (hletter : ∀ᵐ ω ∂μ, ∀ i, ∀ j ∈ Icc ((c.D 0).s i) ((c.D 0).n i),
      log (((c.D 0).block i).L (Z ω).1.1 ((c.D 0).coord i (Z ω).1.1 (Z ω).1.2) j ((Z ω).2 j)) =
        if j ∈ O then L j ω else 0)
    {M₀ : ℝ} (hm₀ : 0 ≤ M₀) (ht : c.StartsBounded M₀)
    (ν : Measure B) [IsProbabilityMeasure ν]
    (f : Scales → B) (hfSide : MeasurePreserving f (Measure.infinitePi p) ν)
    (hr : ∀ m, (c.R m).Side f)
    (ha : ∀ x v w, a.readout.g v = a.readout.g w →
      f (Function.update x ((c.D 0).s 0) v) = f (Function.update x ((c.D 0).s 0) w)) :
    (c.raw μ₀).map (projected f) ≪ ν.prod (Measure.infinitePi q) ∧
    ∃ Q : Kernel B (Letters A), IsMarkovKernel Q ∧
      ν ⊗ₘ Q = (c.raw μ₀).map (projected f) ∧
      ∀ᵐ v ∂ν, conditionalConclusion q (Q v) := by
  let V := fun ω => visibleSum (hiddenDates r) H (Z ω).1.1
  have ha' : ∀ᵐ ω ∂μ, (c.D 0).Aligns (sparseResets r) o ((Z ω).1.1,(Z ω).2) (Z ω).1.2
      (maskedSum L O ω) (V ω) := by
    filter_upwards [hletter] with ω h
    exact (c.D 0).align_letters (sparseResets r) o _ _ L O ω (V ω) hstart hfee
      (fun i => hscale i _) h
  have hV : ∀ᵐ ω ∂μ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ t, |V ω t-maskedSum U Set.univ ω t| ≤ D*log (2+(t:ℝ)) := by
    filter_upwards [hu,hX] with ω hh' hx'
    exact visible_error U ω _ (hiddenDates r) hh (sparse_rate_pos r).le (sparse_date_count r) hh' hx'
  have htest := copied_filter_and_tickets hm hi hl (sparseResets r) O I v χ hσ L L' U U' E hs hL hA hf hg
    hγ hM hd hx hq hp
  have hs' : ∀ᵐ ω ∂μ, safePrefixes (sparseResets r) (maskedSum L O ω) (V ω) := by
    filter_upwards [htest,hV] with ω h h'
    exact h.1 ((thinning_iff r O I v χ σ).mpr hsum) (V ω) h'
  obtain ⟨hcap,hvis⟩ := c.raw_from_scores a μ₀ hb hinit (sparseResets r) o Z hz
    (maskedSum L O) V (hγ.trans_lt hx) ha' hs' (by
    filter_upwards [visible_copy_scale U U' E hs hA hg,hV] with ω h h'
    obtain ⟨D,hD,hV'⟩ := h'
    exact visible_scale h hD hV')
  exact c.raw_ac a μ₀ hb hinit hm₀ ht hvis hcap ν f hfSide hr ha

end Restarts
end FilterChain
end Irregular
end

#print axioms Irregular.first_sum
#print axioms Irregular.prior_pair
#print axioms Irregular.FilterChain.Restarts.enter_measurable
#print axioms Irregular.FilterChain.Restarts.raw_formula
#print axioms Irregular.FilterChain.Restarts.coord_first
#print axioms Irregular.FilterChain.Restarts.first_test
#print axioms Irregular.FilterChain.Restarts.first_event
#print axioms Irregular.FilterChain.Restarts.first_ae
#print axioms Irregular.FilterChain.Restarts.first_project
#print axioms Irregular.FilterChain.Restarts.first_safe
#print axioms Irregular.FilterChain.Restarts.raw_scales
#print axioms Irregular.FilterChain.Restarts.raw_from_scores
#print axioms Irregular.FilterChain.Restarts.raw_ac
#print axioms Irregular.FilterChain.Restarts.raw_thinned_ac
