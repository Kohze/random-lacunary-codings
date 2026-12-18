import BinEnergy
import FiberUpdate
import ResetEnergy
import SeedIdentity
import SeedReset

open MeasureTheory Real
noncomputable section
namespace Irregular

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem reset_mass {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f) :
    Integrable (resetAverage μ f) ∧ ∫ z, resetAverage μ f z = ∫ z, f z := by
  let H := fun w : ℝ × ℝ => f (w.2-w.1)
  have hm : StronglyMeasurable H :=
    (hf.comp (measurable_snd.sub measurable_fst)).stronglyMeasurable
  have hj : Integrable H (μ.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro u
      simp only [H,sub_eq_add_neg]
      exact (measurePreserving_add_right volume (-u)).integrable_comp_of_integrable hi
    have he (u : ℝ) : (∫ z, ‖H (u,z)‖) = ∫ z, ‖f z‖ :=
      integral_sub_right_eq_self (fun z => ‖f z‖) u
    simp only [he]
    exact integrable_const _
  refine ⟨hj.integral_prod_right,?_⟩
  unfold resetAverage
  rw [← integral_integral_swap (f:=fun u z => H (u,z)) hj]
  have ht (u : ℝ) : (∫ z, H (u,z)) = ∫ z, f z := integral_sub_right_eq_self f u
  simp only [ht,integral_const,probReal_univ,one_smul]

omit [IsProbabilityMeasure μ] in
theorem reset_support {f : ℝ → ℝ} {R C : ℝ} (hμ : ∀ᵐ u ∂μ, u ∈ Set.Icc (-R) R)
    (hf : ∀ t, t ∉ Set.Icc (-C) C → f t = 0) :
    ∀ z, z ∉ Set.Icc (-(R+C)) (R+C) → resetAverage μ f z = 0 := by
  intro z hz
  apply integral_eq_zero_of_ae
  filter_upwards [hμ] with u hu
  apply hf
  intro h
  exact hz ⟨by linarith [h.1,hu.1],by linarith [h.2,hu.2]⟩

theorem reset_joint {Y : Type*} [MeasurableSpace Y] {K : Y → ℝ → ℝ}
    (hk : Measurable (Function.uncurry K)) :
    Measurable (fun z : Y × ℝ => resetAverage μ (K z.1) z.2) := by
  have hm : Measurable (fun z : (Y × ℝ) × ℝ => K z.1.1 (z.1.2-z.2)) :=
    hk.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular.Report
variable {ι : Type*} {m : Measure ℝ} [IsProbabilityMeasure m] (r : Report m ι)

def radius := max |log r.a| |log r.b|

theorem support_bin (x u : ℝ) (hu : u ∉ Set.Icc (-r.radius) r.radius) :
    r.kernel x u = 0 := by
  have he : exp u ∉ Set.Icc r.a r.b := by
    intro h
    apply hu
    have hl := Real.log_le_log r.ha h.1
    have hr := Real.log_le_log (exp_pos u) h.2
    rw [log_exp] at hl hr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hl),
      hr.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  unfold kernel logBin binDensity Set.indicator
  split
  · simp [logDensity,r.hs _ he]
  · exact zero_div _

theorem kernel_facts (x : ℝ) :
    Measurable (r.kernel x) ∧ (∀ u, 0 ≤ r.kernel x u) ∧ Integrable (r.kernel x) ∧
      (∫ u, r.kernel x u) ≤ 1 :=
  bin_density_mass volume (logDensity_measurable r.hp) (logDensity_integrable r.hi)
    (fun _ => mul_nonneg (exp_pos _).le (r.hn _))
    ((r.readout.ht _ (r.readout.hg x)).preimage Real.measurable_exp)

theorem kernel_energy {M : ℝ} (hab : r.a ≤ r.b) (hm : 0 ≤ M) (hp : ∀ x, r.ψ x ≤ M) :
    ∃ E : ℝ, ∀ x : ℝ, Integrable (fun u => r.kernel x u ^ 2) ∧
      (∫ u, r.kernel x u ^ 2) ≤ E := by
  let e := fun i => ∫ u, logBin r.ψ (fun j => {v | r.readout.g v = j}) i u ^ 2
  refine ⟨∑ i ∈ r.readout.T, e i,fun x => ⟨?_,?_⟩⟩
  · exact (single_bin_energy volume (logDensity_integrable r.hi)
      (mul_nonneg (r.ha.le.trans hab) hm) (ae_of_all _ (logDensity_bounds r.ha hab
        (fun x => ⟨r.hn x,hp x⟩) r.hs))
      ((r.readout.ht _ (r.readout.hg x)).preimage Real.measurable_exp)).1
  exact single_le_sum (f:=e) (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (r.readout.hg x)

end Irregular.Report
end

open MeasureTheory Real
noncomputable section
namespace Irregular.Report
variable {A ι : Type*} [MeasurableSpace A] {s : ℕ}
  {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
  (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]
  (r : Report (p s) ι) (μ : Measure ℝ) [IsProbabilityMeasure μ]

def smooth (x : Scales) := resetAverage μ (r.kernel (x s))

theorem smooth_measurable : Measurable (Function.uncurry (r.smooth μ)) :=
  (reset_joint μ r.kernel_joint).comp
    (show Measurable (fun z : Scales × ℝ => (z.1 s,z.2)) by fun_prop)

theorem smooth_mass :
    (∀ x, (∫ u, r.smooth μ x u) ≤ 1) ∧
    ∀ᵐ x ∂Measure.infinitePi p, (∫ u, r.smooth μ x u) = 1 := by
  have he (x : Scales) : (∫ u, r.smooth μ x u) = ∫ u, r.kernel (x s) u :=
    (reset_mass μ (r.kernel_facts _).1 (r.kernel_facts _).2.2.1).2
  refine ⟨fun x => (he x).trans_le (r.kernel_facts _).2.2.2,?_⟩
  filter_upwards [(measurePreserving_eval_infinitePi p s).quasiMeasurePreserving.ae
    (reading_nonnull r.readout)] with x hx
  exact (he x).trans (reading_unit r.readout r.ha r.hp r.hn r.hs r.hm hx)

theorem smooth_finite {M : ℝ} (hab : r.a ≤ r.b) (hm : 0 ≤ M) (hp : ∀ x, r.ψ x ≤ M) :
    (∀ x, Integrable (fun u => r.smooth μ x u ^ 2)) ∧
    Integrable (fun z : Scales × ℝ => r.smooth μ z.1 z.2 ^ 2)
      ((Measure.infinitePi p).prod volume) := by
  obtain ⟨E,hE⟩ := r.kernel_energy hab hm hp
  have h (x : Scales) := reset_contraction μ (r.kernel_facts (x s)).1 (hE (x s)).1
  have hi := (r.smooth_measurable μ).pow_const 2
  refine ⟨fun x => (h x).1,(integrable_prod_iff hi.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun x => (h x).1),?_⟩⟩
  refine (integrable_const E).mono' hi.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖∫ u, ‖r.smooth μ x u ^ 2‖‖ ≤ E
  have hnorm (u : ℝ) : ‖r.smooth μ x u ^ 2‖ = r.smooth μ x u ^ 2 :=
    Real.norm_of_nonneg (sq_nonneg _)
  simp only [hnorm]
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact (h x).2.trans (hE _).2

theorem first_seed {M R : ℝ} (hab : r.a ≤ r.b) (hm : 0 ≤ M) (hp : ∀ x, r.ψ x ≤ M)
    (hμ : ∀ᵐ u ∂μ, u ∈ Set.Icc (-R) R) :
    ∃ F : Incoming A s (R+r.radius), F.finite p q ∧ ∀ x y, F.f x y = r.smooth μ x := by
  obtain ⟨hi,hj⟩ := r.smooth_finite μ hab hm hp
  let F : Incoming A s (R+r.radius) := {
    f := fun x _ => r.smooth μ x
    nonneg := fun x _ _ => integral_nonneg fun _ => (r.kernel_facts (x s)).2.1 _
    joint := (r.smooth_measurable μ).comp measurable_fst
    square := fun x _ => hi x
    support := fun x _ => reset_support μ hμ (r.support_bin (x s))
    past := by
      intro _ x x' he
      simp only [smooth]
      rw [he s le_rfl]
    prior := fun _ _ _ _ => rfl }
  refine ⟨F,?_,fun _ _ => rfl⟩
  exact (measurePreserving_fst (μ:=((Measure.infinitePi p).prod (volume : Measure ℝ)))
    (ν:=Measure.infinitePi q)).integrable_comp_of_integrable hj

end Irregular.Report
end

open MeasureTheory Real
noncomputable section
namespace Irregular

theorem prior_test (μ : Measure ℝ) [IsProbabilityMeasure μ] {K H : ℝ → ℝ}
    (hk : Measurable K) (hi : Integrable K) (hh : Measurable H)
    {B : ℝ} (hb : ∀ x, |H x| ≤ B) :
    (∫ z, resetAverage μ K z * H z) = ∫ v, K v * ∫ u, H (u+v) ∂μ := by
  let F := fun w : ℝ × ℝ => K (w.2-w.1)
  have hm : Measurable F := hk.comp (measurable_snd.sub measurable_fst)
  have hj : Integrable F (μ.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro u
      simp only [F,sub_eq_add_neg]
      exact (measurePreserving_add_right volume (-u)).integrable_comp_of_integrable hi
    have he (u : ℝ) : (∫ z, ‖F (u,z)‖) = ∫ z, ‖K z‖ :=
      integral_sub_right_eq_self (fun z => ‖K z‖) u
    simp only [he]
    exact integrable_const _
  have h₁ : Integrable (fun w : ℝ × ℝ => K (w.2-w.1)*H w.2) (μ.prod volume) := by
    refine (hj.norm.mul_const B).mono' (hm.mul (hh.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards with w
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have h₂ : Integrable (fun w : ℝ × ℝ => K w.2*H (w.1+w.2)) (μ.prod volume) := by
    have hv : Integrable (fun w : ℝ × ℝ => K w.2) (μ.prod volume) :=
      measurePreserving_snd.integrable_comp_of_integrable hi
    refine (hv.norm.mul_const B).mono' (by fun_prop) ?_
    filter_upwards with w
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  simp only [resetAverage,← integral_mul_const,← integral_const_mul]
  rw [← integral_integral_swap (f:=fun u z => K (z-u)*H z) h₁,
    ← integral_integral_swap (f:=fun u v => K v*H (u+v)) h₂]
  apply integral_congr_ae
  filter_upwards with u
  simpa only [add_sub_cancel_left] using
    (integral_add_left_eq_self (fun z => K (z-u)*H z) u).symm

end Irregular
end

open MeasureTheory Real
noncomputable section
namespace Irregular.Report
variable {ι : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]

theorem first_fiber (r : Report m ι) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) {H : ℝ → ℝ} (hh : Measurable H) {B : ℝ} (hb : ∀ x, |H x| ≤ B) :
    let E := {v | r.readout.g v = r.readout.g x}
    (∫ v in E, (∫ u, H (u+log v) ∂μ) ∂m) =
      m.real E * ∫ z, resetAverage μ (r.kernel x) z * H z := by
  intro E
  have he : MeasurableSet E := r.readout.ht _ (r.readout.hg x)
  let φ := fun v => ∫ u, H (u+v) ∂μ
  have hφ : Measurable φ := by
    have h : Measurable fun z : ℝ × ℝ => H (z.2+z.1) := by fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hc (v) : |φ v| ≤ B := by
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le (f:=fun u => H (u+v))
      (integrable_const (μ:=μ) B) (ae_of_all _ (fun u => hb (u+v)))
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hq : m.real E = ∫ v in E, r.ψ v := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul] using
      report_integral r.hp r.hn r.hm he (fun _ => 1)
  rw [report_integral r.hp r.hn r.hm he _,hq,
    prior_test μ (r.kernel_facts x).1 (r.kernel_facts x).2.2.1 hh hb]
  refine (posterior_bin r.ha r.hp r.hi r.hn r.hs he hφ hc).2.2.trans ?_
  apply congrArg (_ * ·)
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end Irregular.Report
end

#print axioms Irregular.reset_mass
#print axioms Irregular.reset_support
#print axioms Irregular.reset_joint
#print axioms Irregular.Report.support_bin
#print axioms Irregular.Report.kernel_facts
#print axioms Irregular.Report.kernel_energy
#print axioms Irregular.Report.smooth_measurable
#print axioms Irregular.Report.smooth_mass
#print axioms Irregular.Report.smooth_finite
#print axioms Irregular.Report.first_seed
#print axioms Irregular.prior_test
#print axioms Irregular.Report.first_fiber
