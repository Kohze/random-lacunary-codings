import ChainAC
import EnergyDecay
import FilterData
import JointFilter
import LiveMeasurable
import OpeningBound
import ProductChannel
import SeedTilt

open MeasureTheory
noncomputable section
namespace Irregular

variable {A : Type*} [MeasurableSpace A]
    (p : ℕ → Measure A) [∀ j, IsProbabilityMeasure (p j)]
    (q : ℕ → Measure A) [∀ j, IsProbabilityMeasure (q j)]

theorem suffix_same (k : ℕ) (he : ∀ j ≥ k, p j = q j) :
    (Measure.infinitePi p).map (dropLetters k) = (Measure.infinitePi q).map (dropLetters k) := by
  have hi : Function.Injective (fun j : ℕ => k + j) := fun _ _ h => Nat.add_left_cancel h
  have hs : (fun j : ℕ => p (k+j)) = (fun j : ℕ => q (k+j)) :=
    funext fun j => he (k+j) (Nat.le_add_right k j)
  exact (Measure.map_infinitePi_infinitePi_of_inj (P:=p) hi).trans
    ((congrArg (fun m : ℕ → Measure A => Measure.infinitePi m) hs).trans
      (Measure.map_infinitePi_infinitePi_of_inj (P:=q) hi).symm)

/-- Reinstate the discarded prefix by repeating the first suffix letter.
    No default symbol or countability assumption is required. -/
theorem suffix_same_real (k : ℕ) (he : ∀ j ≥ k, p j = q j)
    (E : Set (Letters A)) (hE : MeasurableSet E)
    (hd : ∀ y y', (∀ j ≥ k, y j = y' j) → (y ∈ E ↔ y' ∈ E)) :
    (Measure.infinitePi p).real E = (Measure.infinitePi q).real E := by
  let restore (y : Letters A) (j : ℕ) := y (j-k)
  have hm : Measurable (dropLetters (A:=A) k) :=
    Measurable.of_eval fun j => measurable_pi_apply (k+j)
  have hr : Measurable restore := Measurable.of_eval fun j => measurable_pi_apply (j-k)
  have hh : dropLetters k ⁻¹' (restore ⁻¹' E) = E := by
    ext y
    exact hd (restore (dropLetters k y)) y fun j hj => by
      simp only [restore,dropLetters,Nat.add_sub_of_le hj]
  have hu := congrArg (fun μ : Measure (Letters A) => μ (restore ⁻¹' E)) (suffix_same p q k he)
  rw [Measure.map_apply hm (hE.preimage hr),Measure.map_apply hm (hE.preimage hr),hh] at hu
  exact congrArg ENNReal.toReal hu

end Irregular
end

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Irregular

variable {A : Type*} [MeasurableSpace A]

def eventTest (π : Scales × ℝ → ℕ → Measure A) [∀ x i, IsProbabilityMeasure (π x i)]
    (E : Set ((Scales × ℝ) × Letters A)) (x : Scales) (u : ℝ) :=
  (Measure.infinitePi (π (x,u))).real {y | ((x,u),y) ∈ E}

theorem eventTest_measurable (π : Scales × ℝ → ℕ → Measure A)
    [∀ x i, IsProbabilityMeasure (π x i)]
    (h : Measurable fun z => Measure.infinitePi (π z))
    (E : Set ((Scales × ℝ) × Letters A)) (he : MeasurableSet E) :
    Measurable (Function.uncurry (eventTest π E)) := by
  have hm : Measurable (fun z => channelKernel π h z (Prod.mk z ⁻¹' E)) :=
    Kernel.measurable_kernel_prodMk_left he
  exact hm.ennreal_toReal

theorem eventTest_bound (π : Scales × ℝ → ℕ → Measure A)
    [∀ x i, IsProbabilityMeasure (π x i)]
    (E : Set ((Scales × ℝ) × Letters A)) (x : Scales) (u : ℝ) :
    |eventTest π E x u| ≤ 1 := by
  rw [eventTest,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- The conditional probability is bounded for arbitrary measurable
    events, without restricting the dates on which the letters are used. -/
theorem seed_event_full (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (g : Scales → ℝ → ℝ) (hg : Measurable (Function.uncurry g))
    (hg₀ : ∀ x u, 0 ≤ g x u)
    (hg₁ : ∀ᵐ x ∂Measure.infinitePi p, (∫ u, g x u) = 1)
    (π : Scales × ℝ → ℕ → Measure A) [∀ x i, IsProbabilityMeasure (π x i)]
    (h : Measurable fun z => Measure.infinitePi (π z))
    (E : Set ((Scales × ℝ) × Letters A)) (he : MeasurableSet E) :
    Integrable (fun z : Scales × ℝ => g z.1 z.2 * eventTest π E z.1 z.2)
      ((Measure.infinitePi p).prod volume) ∧
    (seedLaw p g ⊗ₘ channelKernel π h).real E =
      ∫ x, (∫ u, g x u * eventTest π E x u) ∂Measure.infinitePi p := by
  let _ := seed_probability p g hg hg₀ hg₁
  let H := Function.uncurry (eventTest π E)
  have hi : Integrable H (seedLaw p g) :=
    (integrable_const (1:ℝ)).mono' (eventTest_measurable π h E he).aestronglyMeasurable
      (ae_of_all _ fun z => eventTest_bound π E z.1 z.2)
  have ht : (seedLaw p g ⊗ₘ channelKernel π h).real E = ∫ z, H z ∂seedLaw p g :=
    channel_event (seedLaw p g) π h E he
  have hm : Measurable (fun z : Scales × ℝ => ENNReal.ofReal (g z.1 z.2)) := hg.ennreal_ofReal
  have hfin : ∀ᵐ z ∂(Measure.infinitePi p).prod (volume : Measure ℝ),
      ENNReal.ofReal (g z.1 z.2) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hc : (fun z : Scales × ℝ => (ENNReal.ofReal (g z.1 z.2)).toReal • H z) =
      fun z => g z.1 z.2 * eventTest π E z.1 z.2 := by
    funext z
    rw [ENNReal.toReal_ofReal (hg₀ _ _),smul_eq_mul]
    rfl
  rw [seedLaw,integrable_withDensity_iff_integrable_smul' hm hfin,hc] at hi
  rw [seedLaw,integral_withDensity_eq_integral_toReal_smul hm hfin,hc] at ht
  exact ⟨hi,ht.trans (integral_prod _ hi)⟩

theorem seed_event (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (g : Scales → ℝ → ℝ) (hg : Measurable (Function.uncurry g))
    (hg₀ : ∀ x u, 0 ≤ g x u)
    (hg₁ : ∀ᵐ x ∂Measure.infinitePi p, (∫ u, g x u) = 1)
    (π : Scales × ℝ → ℕ → Measure A) [∀ x i, IsProbabilityMeasure (π x i)]
    (h : Measurable fun z => Measure.infinitePi (π z))
    (E : Set ((Scales × ℝ) × Letters A)) (he : MeasurableSet E) :
    (seedLaw p g ⊗ₘ channelKernel π h).real E =
      ∫ x, (∫ u, g x u * eventTest π E x u) ∂Measure.infinitePi p :=
  (seed_event_full p g hg hg₀ hg₁ π h E he).2

theorem seed_event_pair (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]
    (g : Scales → ℝ → ℝ) (hg : Measurable (Function.uncurry g))
    (hg₀ : ∀ x u, 0 ≤ g x u)
    (hg₁ : ∀ᵐ x ∂Measure.infinitePi p, (∫ u, g x u) = 1)
    (π : Scales × ℝ → ℕ → Measure A) [∀ x i, IsProbabilityMeasure (π x i)]
    (h : Measurable fun z => Measure.infinitePi (π z))
    (E : Set ((Scales × ℝ) × Letters A)) (he : MeasurableSet E) :
    (seedLaw p g ⊗ₘ channelKernel π h).real E =
      ∫ w, pairValue (fun w => g w.1) (fun w => eventTest π E w.1) w ∂recordLaw p q := by
  rw [seed_event p g hg hg₀ hg₁ π h E he]
  symm
  exact (integral_fun_fst (μ:=Measure.infinitePi p) (ν:=Measure.infinitePi q)
    (fun x => ∫ u, g x u * eventTest π E x u)).trans (by rw [probReal_univ,one_smul])

end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

open FilterChain
variable {ι Ω : Type*} [MeasurableSpace Ω] {t : ℕ}

/-- Subprobability profiles may have exceptional histories of zero mass.
    Normalization is used only after lifting its almost-sure statement. -/
theorem first_delta_bound_ae (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Test p q ι t)
    (r : Reading (p (t+1)) ι) (hr : T.b = some r)
    {ψ : ℝ → ℝ} (hp : Measurable ψ) (hψ : Integrable ψ) (hp₀ : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, x ∉ Set.Icc T.a T.c → ψ x = 0)
    (hl : p (t+1) = volume.withDensity (fun x => ENNReal.ofReal (ψ x)))
    {B R : ℝ} (hb : 0 ≤ B) (hw : ∀ y v, |T.W y v - 1| ≤ B)
    {F : Ω → ℝ → ℝ} (hf : Measurable (Function.uncurry F)) (hn : ∀ x u, 0 ≤ F x u)
    (hi : ∀ x, Integrable (F x)) (hm : ∀ x, (∫ u, F x u) ≤ 1)
    (hunit : ∀ᵐ x ∂μ, (∫ u, F x u) = 1)
    (hj : Integrable (fun z => F z.1 z.2 ^ 2) (μ.prod volume))
    (hz : ∀ x u, u ∉ Set.Icc (-R) R → F x u = 0) {V : Ω → ℝ} (hv : Measurable V) (L : ℝ) :
    let P := μ.prod ((p (t+1)).prod (q (t+1)))
    Integrable (firstDelta T r ψ F V) P ∧
    (∫ z, |firstDelta T r ψ F V z| ∂P) ≤
      exp (-L/2) * (1 + T.D * exp R * ∫ z, F z.1 z.2 ^ 2 ∂μ.prod volume) +
        B * μ.real {x | V x < L} := by
  intro P
  obtain ⟨hu,he⟩ := startup μ T hb hw hf hn hi hm hj hz hv L
  have hn' : ∀ᵐ z ∂P, (p (t+1)).real {v | r.g v = r.g z.2.1} ≠ 0 :=
    (show MeasurePreserving (fun z => z.2.1) P (p (t+1)) from
      measurePreserving_fst.comp measurePreserving_snd).quasiMeasurePreserving.ae (reading_nonnull r)
  have hunit' : ∀ᵐ z ∂P, (∫ u, F z.1 u) = 1 :=
    (show MeasurePreserving Prod.fst P μ from measurePreserving_fst).quasiMeasurePreserving.ae hunit
  have heq : startChange T F V =ᵐ[P] firstDelta T r ψ F V := by
    filter_upwards [hn',hunit'] with z h hmass
    have hg := reading_unit r T.ha hp hp₀ hs hl h
    have hk := bin_density_mass volume (logDensity_measurable hp) (logDensity_integrable hψ)
      (fun u => mul_nonneg (exp_pos _).le (hp₀ _))
      ((r.ht _ (r.hg z.2.1)).preimage Real.measurable_exp)
    have hf' : Measurable (F z.1) := hf.comp measurable_prodMk_left
    have hw' : Measurable (T.W z.2.2) := T.hw.comp measurable_prodMk_left
    obtain ⟨hsp,hse⟩ := spread_mass hk.1 hk.2.2.1 hg hf' (hi z.1)
    have hc := centered_mass hsp (L:=fun u => T.W z.2.2 (exp (V z.1+u)))
      (by fun_prop) (fun u => hw _ _)
    rw [hse,hmass] at hc
    unfold startChange massChange
    rw [hr,reset_identity r T.ha hp hψ hp₀ hs hl hf' (hi z.1) hw' (hw _) _ _]
    exact hc
  rw [integral_congr_ae (heq.symm.mono fun z h => congrArg abs h)]
  exact ⟨hu.congr heq,he⟩

namespace FilterChain
variable (d : FilterChain p q κ)

/-- Transfer the almost-sure startup estimate to the first report and letter. -/
theorem opening_bound_ae {t : ℕ} (ht : d.s 0 = t+1)
    (T : Test p q ι t) (r : Reading (p (t+1)) ι) (hr : T.b = some r)
    {ψ : ℝ → ℝ} (hp : Measurable ψ) (hψ : Integrable ψ) (hp₀ : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, x ∉ Set.Icc T.a T.c → ψ x = 0)
    (hl : p (t+1) = volume.withDensity (fun x => ENNReal.ofReal (ψ x)))
    {B R : ℝ} (hb : 0 ≤ B) (hw : ∀ y v, |T.W y v - 1| ≤ B)
    {F : Scales × Letters A → ℝ → ℝ} (hf : Measurable (Function.uncurry F))
    (hn : ∀ x u, 0 ≤ F x u) (hi : ∀ x, Integrable (F x)) (hm : ∀ x, (∫ u, F x u) ≤ 1)
    (hunit : ∀ᵐ x ∂recordLaw p q, (∫ u, F x u) = 1)
    (hj : Integrable (fun z => F z.1 z.2 ^ 2) ((recordLaw p q).prod volume))
    (hz : ∀ x u, u ∉ Set.Icc (-R) R → F x u = 0)
    {V : Scales × Letters A → ℝ} (hv : Measurable V)
    (he : ∀ w : Scales × Letters A, ∀ a y,
      d.initial.f (Function.update w.1 (t+1) a) (Function.update w.2 (t+1) y) =
        spread (logBin ψ (fun j => {v | r.g v = j}) (r.g a)) (F w))
    (hL : ∀ w : Scales × Letters A, ∀ a u y,
      (d.block 0).L (Function.update w.1 (t+1) a) u (t+1) y =
        T.W y (exp (V w+u))) (L : ℝ) :
    Integrable d.opening (recordLaw p q) ∧
    (∫ w, |d.opening w| ∂recordLaw p q) ≤
      exp (-L/2) * (1 + T.D * exp R * ∫ z, F z.1 z.2 ^ 2 ∂(recordLaw p q).prod volume) +
        B * (recordLaw p q).real {x | V x < L} := by
  obtain ⟨hu,hb'⟩ := first_delta_bound_ae (recordLaw p q) T r hr hp hψ hp₀ hs hl hb hw
    hf hn hi hm hunit hj hz hv L
  let P := (recordLaw p q).prod ((p (t+1)).prod (q (t+1)))
  let g := fun z : (Scales × Letters A) × (ℝ × A) =>
    (Function.update z.1.1 (t+1) z.2.1, Function.update z.1.2 (t+1) z.2.2)
  have hg : MeasurePreserving g P (recordLaw p q) := pair_refresh p q _
  have e : d.opening ∘ g = firstDelta T r ψ F V := by
    funext z
    simp only [Function.comp_apply,opening,g,ht,Function.update_self,he z.1,hL z.1,firstDelta]
  constructor
  · rw [← hg.map_eq, integrable_map_measure d.opening_measurable.aestronglyMeasurable
      hg.measurable.aemeasurable,e]
    exact hu
  have ha : Measurable (fun w => |d.opening w|) := by
    simp_rw [← Real.norm_eq_abs]
    exact d.opening_measurable.norm
  have hh := integral_map (μ:=P) hg.measurable.aemeasurable ha.aestronglyMeasurable
  rw [hg.map_eq] at hh
  rw [hh]
  simpa only [← e,Function.comp_apply] using hb'

end FilterChain
end Irregular
end

open Filter Real
open scoped Topology
noncomputable section
namespace Irregular

/-- Vanishing restart expense along arbitrary diverging terminal dates. -/
theorem start_limit (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    {C B : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B)
    (a e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (h₀ : ∀ m, 0 ≤ a m)
    (ha : ∀ m, a (m+1) ≤ exp (-(n m:ℝ)^(1/3:ℝ)/2) *
      (1 + C^2 * exp (C*(log (2+(n m:ℝ)))^2)) + B * e m) :
    Tendsto a atTop (𝓝 0) := by
  let D := 1 + C^2
  have hd : C ≤ D := by unfold D; nlinarith [sq_nonneg (C-1)]
  have hi := (innovation_summable (hc.trans hd)).tendsto_atTop_zero.comp hn
  have hu : Tendsto (fun m => innovationCost D (n m) + B * |e m|) atTop (𝓝 0) := by
    simpa only [Function.comp_def,abs_zero,mul_zero,add_zero] using hi.add (he.abs.const_mul B)
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun m => h₀ (m+1)) (fun m => (ha m).trans ?_)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hb)
  let x := (log (2+(n m:ℝ)))^2
  have hx : 0 ≤ x := sq_nonneg _
  have h₁ : 1 ≤ exp (D*x) := one_le_exp_iff.mpr (mul_nonneg (hc.trans hd) hx)
  have h₂ : exp (C*x) ≤ exp (D*x) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd hx)
  unfold innovationCost
  rw [exp_add, mul_left_comm D]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  change 1 + C^2 * exp (C*x) ≤ (1+C^2) * exp (D*x)
  rw [add_mul,one_mul]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))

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


structure Restarts (p : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (p j)]
    (q : ℕ → Measure A) [∀ j, IsProbabilityMeasure (q j)] (κ ι τ : Type*) (C : ℝ) where
  D : ℕ → FilterChain p q κ
  R : ∀ m, Reports (D m) τ
  b : ∀ m, Budget (D m) ι C
  a : ∀ m, (D m).Seed
  calibrated : ∀ m, (D m).Calibrated
  starts : ∀ m i, (D m).s i = (D 0).s (m+i)
  ends : ∀ m i, (D m).n i = (D 0).n (m+i)
  scale : ∀ m i, ((D m).block i).V = ((D 0).block (m+i)).V
  likelihood : ∀ m i, ((D m).block i).L = ((D 0).block (m+i)).L
  fee : ∀ m i, ((D m).block i).G = ((D 0).block (m+i)).G
  reset : ∀ m x, (a (m+1)).g x = spread (((D 0).block m).K x) ((a m).g x)

namespace Restarts
variable (c : Restarts p q κ ι τ C)

def move (m : ℕ) (z : (Scales × ℝ) × Letters A) :=
  ((z.1.1, (c.D 0).coord m z.1.1 z.1.2),z.2)

theorem move_measurable (m : ℕ) : Measurable (c.move m) :=
  ((measurable_fst.comp measurable_fst).prodMk
    (((c.D 0).coord_measurable m).comp measurable_fst)).prodMk measurable_snd

theorem coord_add (m i : ℕ) (x : Scales) (u : ℝ) :
    (c.D 0).coord (m+i) x u = (c.D m).coord i x ((c.D 0).coord m x u) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc]
    change (c.D 0).coord (m+i) x u + log (x ((c.D 0).n (m+i)+1)) =
      (c.D m).coord i x ((c.D 0).coord m x u) + log (x ((c.D m).n i+1))
    rw [ih,c.ends m i]

theorem coord_past (m i j : ℕ) (hj : j < m) (x : Scales) (u a : ℝ) :
    (c.D m).coord i (Function.update x ((c.D 0).n j+1) a) u = (c.D m).coord i x u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hne : (c.D m).n i+1 ≠ (c.D 0).n j+1 := by
      rw [c.ends]
      have := (c.D 0).block_before (show j < m+i by omega)
      have := ((c.D 0).block (m+i)).hsn
      omega
    change (c.D m).coord i (Function.update x ((c.D 0).n j+1) a) u +
      log (Function.update x ((c.D 0).n j+1) a ((c.D m).n i+1)) =
      (c.D m).coord i x u + log (x ((c.D m).n i+1))
    rw [ih,Function.update_of_ne hne]

theorem signal_shift (m : ℕ) (x : Scales) (u : ℝ) (j : ℕ) (hj : (c.D m).s 0 ≤ j) :
    (c.b m).signal (x,(c.D 0).coord m x u) j = (c.b 0).signal (x,u) j := by
  let i := (c.b m).i j
  have h := (c.b m).ht j hj
  have he : j ∈ Icc ((c.D 0).s (m+i)) ((c.D 0).n (m+i)) := by
    rw [← c.starts,← c.ends]
    exact h
  rw [(c.b m).signal_block i j h,(c.b 0).signal_block (m+i) j he]
  simp only [c.coord_add m i,c.likelihood m i]

theorem signal_past (m k : ℕ) (hk : k < m) (x : Scales) (a b : ℝ)
    (h : ((c.R 0).rep k).readout.g a = ((c.R 0).rep k).readout.g b)
    (u : ℝ) (j : ℕ) :
    (c.b m).signal (Function.update x ((c.D 0).n k+1) a,u) j =
    (c.b m).signal (Function.update x ((c.D 0).n k+1) b,u) j := by
  funext y
  have he := ((c.R 0).visible (m+(c.b m).i j) k (by omega) x a b h).2
  simp only [Budget.signal,c.coord_past m _ k hk,c.likelihood m ((c.b m).i j),he]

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

def density (m : ℕ) (w : Record A) := (c.a m).g w.1

theorem density_mass (m : ℕ) : FiniteMass (c.density m) := by
  have he : c.density m = (c.D m).entering (fun _ => 0) 0 := by
    funext w
    exact ((c.a m).initial w.1 w.2).symm
  rw [he]
  exact (c.D m).entering_mass (c.a m).start_mass _ _

theorem density_past (m : ℕ) (w : Record A) (v : ℝ) :
    c.density m (reroll ((c.D 0).n m+1) w v) = c.density m w := by
  unfold density reroll
  simp only [← (c.a m).initial _ w.2]
  apply (c.D m).initial.past
  intro k hk
  have hn : (c.D m).s 0 ≤ (c.D 0).n m := by
    rw [c.starts m 0,Nat.add_zero]
    exact ((c.D 0).block m).hsn
  exact Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le (hk.trans hn))) _ _

theorem seed_trace (m : ℕ) {H : Record A → ℝ → ℝ}
    (hh : BTest H) (ho : (c.R 0).Observed m H) :
    (∫ w, pairValue (c.density m) H w ∂recordLaw p q) =
      ∫ w, pairValue (c.density 0) (fun v u => H v ((c.D 0).coord m v.1 u)) w ∂recordLaw p q := by
  induction m generalizing H with
  | zero => rfl
  | succ m ih =>
    have hk (w : Record A) : c.density (m+1) w =
        spread (((c.R 0).rep m).kernel (w.1 ((c.D 0).n m+1))) (c.density m w) := by
      rw [← (c.R 0).kernel]
      exact c.reset m w.1
    refine (pair_reset ((c.R 0).rep m) (c.density_mass m) (c.density_mass (m+1))
      hh (c.density_past m) hk (ho m (Nat.lt_succ_self _))).trans ?_
    exact ih (hh.pull _) ((c.R 0).pull_observed ho)

end Restarts
end FilterChain
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
namespace FilterChain
namespace Restarts

variable {A κ ι τ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    {C : ℝ} (c : Restarts p q κ ι τ C)

private theorem seed_swap (m : ℕ) :
    Integrable (fun z : Record A × ℝ => c.density m z.1 z.2 ^ 2) ((recordLaw p q).prod volume) ∧
    (∫ z : Record A × ℝ, c.density m z.1 z.2 ^ 2 ∂(recordLaw p q).prod volume) =
      (c.D m).initial.energy p q := by
  let h := swap_second (Measure.infinitePi p) (Measure.infinitePi q) (volume : Measure ℝ)
  let H := fun z : (Scales × ℝ) × Letters A => (c.D m).initial.value z ^ 2
  have hi : Integrable H (jointLaw p q) := (c.D m).finite
  have he : (fun z : Record A × ℝ => c.density m z.1 z.2 ^ 2) =
      fun z => H ((z.1.1,z.2),z.1.2) := by
    funext z
    simp only [density,H,Incoming.value,(c.a m).initial]
  rw [he]
  refine ⟨h.integrable_comp_of_integrable hi,?_⟩
  exact ((congrArg (fun ν => ∫ z, H z ∂ν) h.map_eq.symm).trans
      (integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hi.1))).symm

/-- The true restart densities contract in squared norm under every reset. -/
theorem seed_energy (m : ℕ) :
    Integrable (fun z : Record A × ℝ => c.density m z.1 z.2 ^ 2) ((recordLaw p q).prod volume) ∧
    (∫ z : Record A × ℝ, c.density m z.1 z.2 ^ 2 ∂(recordLaw p q).prod volume) ≤
      (c.D 0).initial.energy p q := by
  induction m with
  | zero => exact ⟨(c.seed_swap 0).1,(c.seed_swap 0).2.le⟩
  | succ m ih =>
    have hi := (c.seed_swap (m+1)).1
    refine ⟨hi,le_trans ?_ ih.2⟩
    rw [integral_prod _ hi,integral_prod _ ih.1]
    apply integral_mono hi.integral_prod_left ih.1.integral_prod_left
    intro w
    let B := (c.D 0).block m
    have hf : Integrable (fun u => (c.a m).g w.1 u ^ 2) := by
      rw [← (c.a m).initial w.1 w.2]
      exact (c.D m).initial.square _ _
    simp only [density,c.reset m w.1]
    exact (spread_square_bound (B.hkn w.1) (B.hkm.comp measurable_prodMk_left)
      (B.hk₂ w.1) (B.hk w.1) (B.hk₁ w.1) ((c.a m).joint.comp measurable_prodMk_left) hf).2

end Restarts
end FilterChain
end Irregular
end

open MeasureTheory Finset Real
open private Irregular.FilterChain.logSafe_joint from LiveMeasurable
noncomputable section
namespace Irregular.FilterChain

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace Restarts
variable {ι τ : Type*} {C : ℝ} (c : Restarts p q κ ι τ C)

/-- Failure at some suffix block, charging the entire original history. -/
def lateFailure (m : ℕ) : Set ((Scales × ℝ) × Letters A) :=
  ⋃ k ≥ m, {z | ¬(c.D 0).logSafe ((c.D 0).realized (z.1.1,z.2) z.1.2) k
    ((c.D 0).n k) (z.1.1,z.2) ((c.D 0).coord k z.1.1 z.1.2)}

theorem lateFailure_measurable (m : ℕ) : MeasurableSet (c.lateFailure m) :=
  MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    ((c.D 0).logSafe_joint k ((c.D 0).n k)).compl

theorem lateFailure_antitone : Antitone c.lateFailure := by
  intro a b h z hz
  obtain ⟨k,hk,he⟩ := Set.mem_iUnion₂.mp hz
  exact Set.mem_iUnion₂.mpr ⟨k,h.trans hk,he⟩

theorem realized_add (m i : ℕ) (w : Record A) (u : ℝ) :
    (c.D m).realized w ((c.D 0).coord m w.1 u) i = (c.D 0).realized w u (m+i) := by
  simp only [realized,c.starts m i,c.ends m i,c.scale m i,c.likelihood m i,c.fee m i,
    c.coord_add m i]

theorem charge_le (m i : ℕ) (w : Record A) (u : ℝ) :
    historyCharge ((c.D m).realized w ((c.D 0).coord m w.1 u)) i ≤
      historyCharge ((c.D 0).realized w u) (m+i) := by
  unfold historyCharge
  rw [sum_range_add]
  simp only [c.realized_add m]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => le_max_right _ _)

theorem safe_shift (m i : ℕ) (w : Record A) (u : ℝ)
    (h : (c.D 0).logSafe ((c.D 0).realized w u) (m+i) ((c.D 0).n (m+i)) w
      ((c.D 0).coord (m+i) w.1 u)) :
    (c.D m).logSafe ((c.D m).realized w ((c.D 0).coord m w.1 u)) i ((c.D m).n i) w
      ((c.D m).coord i w.1 ((c.D 0).coord m w.1 u)) := by
  intro j hj
  rw [c.starts m i,c.ends m i] at hj
  have hh := h j hj
  rw [c.coord_add m i] at hh
  rw [c.likelihood m i,c.scale m i,c.starts m i]
  unfold budgetCap at hh ⊢
  exact hh.trans (sub_le_sub (sub_le_sub le_rfl (c.charge_le m i w u)) le_rfl)

/-- Removing the nonnegative pre-restart charges only relaxes each later cap.
The original endpoint tests include all prefixes of their blocks. -/
theorem move_rejected_subset (m : ℕ) :
    c.move m ⁻¹' (c.D m).everRejected ⊆ c.lateFailure m := by
  intro z hz
  by_contra hn
  have hs (i : ℕ) := c.safe_shift m i (z.1.1,z.2) z.1.2 (by
    intro j hj
    by_contra h
    exact hn (Set.mem_iUnion₂.mpr ⟨m+i,Nat.le_add_right _ _,fun he => h (he j hj)⟩))
  change c.move m z ∈ (c.D m).everRejected at hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨t,ht,he⟩ := Set.mem_iUnion₂.mp hi
  apply he
  refine ⟨fun k _ => hs k,?_⟩
  intro j hj
  exact hs i j (Icc_subset_Icc le_rfl (mem_Icc.mp ht).2 hj)

end Restarts
end Irregular.FilterChain
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
namespace FilterChain
namespace Restarts

variable {A κ ι τ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    {C : ℝ} (c : Restarts p q κ ι τ C)

def admissible (m : ℕ) (E : Set ((Scales × ℝ) × Letters A)) : Prop :=
  MeasurableSet E ∧
    (∀ z y y', (∀ j ≥ (c.D m).s 0, y j = y' j) → ((z,y) ∈ E ↔ (z,y') ∈ E)) ∧
    ∀ j < m, ∀ x u y a b, ((c.R 0).rep j).readout.g a = ((c.R 0).rep j).readout.g b →
      (((Function.update x ((c.D 0).n j+1) a,u),y) ∈ E ↔
        ((Function.update x ((c.D 0).n j+1) b,u),y) ∈ E)

theorem rejected_admissible (m : ℕ) : c.admissible m (c.D m).everRejected := by
  refine ⟨(c.D m).rejected_measurable,?_,?_⟩
  · intro z y y' hy
    simp only [everRejected,Set.mem_iUnion,Set.mem_compl_iff]
    exact exists_congr fun i => exists_congr fun t => exists_congr fun ht =>
      not_congr ((c.D m).jointLive_prefix i ht z y y' fun j hj => hy j (mem_Icc.mp hj).1)
  intro j hj x u y a b h
  have hr : (c.D m).realized (Function.update x ((c.D 0).n j+1) a,y) u =
      (c.D m).realized (Function.update x ((c.D 0).n j+1) b,y) u := by
    funext k
    obtain ⟨hv,hl⟩ := (c.R 0).visible (m+k) j (by omega) x a b h
    simp only [realized,c.coord_past m k j hj,c.scale m k,c.likelihood m k,hv,hl]
  have hs (k t : ℕ) :
      (c.D m).logSafe ((c.D m).realized (Function.update x ((c.D 0).n j+1) a,y) u) k t
        (Function.update x ((c.D 0).n j+1) a,y)
        ((c.D m).coord k (Function.update x ((c.D 0).n j+1) a) u) ↔
      (c.D m).logSafe ((c.D m).realized (Function.update x ((c.D 0).n j+1) b,y) u) k t
        (Function.update x ((c.D 0).n j+1) b,y)
        ((c.D m).coord k (Function.update x ((c.D 0).n j+1) b) u) := by
    obtain ⟨hv,hl⟩ := (c.R 0).visible (m+k) j (by omega) x a b h
    simp only [logSafe,hr,c.coord_past m k j hj,c.scale m k,c.likelihood m k,hv,hl]
  simp only [everRejected,Set.mem_iUnion,Set.mem_compl_iff]
  refine exists_congr fun i => exists_congr fun t => exists_congr fun _ => not_congr ?_
  exact and_congr (forall_congr' fun k => forall_congr' fun _ => hs k _) (hs i t)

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

def law (m : ℕ) := (c.b m).experiment (c.a m) (c.calibrated m)
instance law_prob (m : ℕ) : IsProbabilityMeasure (c.law m) := by unfold law; infer_instance

def test (m : ℕ) (E : Set ((Scales × ℝ) × Letters A)) (w : Record A) :=
  letI := (c.b m).letters_prob (c.calibrated m)
  eventTest (c.b m).letters E w.1

omit [Countable A] [MeasurableSingletonClass A] in
theorem event_test_bounded (rho : Scales × ℝ → ℕ → Measure A) [∀ z i, IsProbabilityMeasure (rho z i)]
    (hm : Measurable fun z => Measure.infinitePi (rho z))
    {E : Set ((Scales × ℝ) × Letters A)} (he : MeasurableSet E) :
    BTest (fun w : Record A => eventTest rho E w.1) := by
  refine ⟨?_,1,zero_le_one,fun w u => eventTest_bound rho E w.1 u⟩
  exact (eventTest_measurable rho hm E he).comp
    (show Measurable (fun z : Record A × ℝ => (z.1.1,z.2)) by fun_prop)

theorem test_bound (m : ℕ) {E : Set ((Scales × ℝ) × Letters A)} (he : MeasurableSet E) :
    BTest (c.test m E) := by
  let _ := (c.b m).letters_prob (c.calibrated m)
  have hm := channel_measurable q (c.b m).letters (c.b m).signal
    (c.b m).signal_measurable (c.b m).signal_nonneg
    ((c.b m).signal_mean (c.calibrated m)) (fun _ _ => rfl)
  exact event_test_bounded (c.b m).letters hm he

theorem law_eq (m : ℕ) {E : Set ((Scales × ℝ) × Letters A)} (he : MeasurableSet E) :
    (c.law m).real E =
      ∫ w, pairValue (c.density m) (c.test m E) w ∂recordLaw p q := by
  let _ := (c.b m).letters_prob (c.calibrated m)
  have hm := channel_measurable q (c.b m).letters (c.b m).signal
    (c.b m).signal_measurable (c.b m).signal_nonneg
    ((c.b m).signal_mean (c.calibrated m)) (fun _ _ => rfl)
  exact seed_event_pair p q (c.a m).g (c.a m).joint (c.a m).nonneg (c.a m).unit
    (c.b m).letters hm E he

omit [Countable A] [MeasurableSingletonClass A] in
theorem test_past (m : ℕ) {E : Set ((Scales × ℝ) × Letters A)}
    (hv : ∀ j < m, ∀ x u y a b, ((c.R 0).rep j).readout.g a = ((c.R 0).rep j).readout.g b →
      (((Function.update x ((c.D 0).n j+1) a,u),y) ∈ E ↔
        ((Function.update x ((c.D 0).n j+1) b,u),y) ∈ E)) :
    (c.R 0).Observed m (c.test m E) := by
  intro j hj w a b h
  funext u
  have ht : (c.b m).letters (Function.update w.1 ((c.D 0).n j+1) a,u) =
      (c.b m).letters (Function.update w.1 ((c.D 0).n j+1) b,u) := by
    funext k
    unfold Budget.letters
    simp only [c.signal_past m j hj w.1 a b h u k]
  have he : {y | ((Function.update w.1 ((c.D 0).n j+1) a,u),y) ∈ E} =
      {y | ((Function.update w.1 ((c.D 0).n j+1) b,u),y) ∈ E} :=
    Set.ext fun y => hv j hj w.1 u y a b h
  simp only [test,eventTest,reroll,he]
  congr 2

omit [Countable A] [MeasurableSingletonClass A] in
theorem test_shift (m : ℕ) {E : Set ((Scales × ℝ) × Letters A)} (he : MeasurableSet E)
    (hd : ∀ z y y', (∀ j ≥ (c.D m).s 0, y j = y' j) → ((z,y) ∈ E ↔ (z,y') ∈ E))
    (w : Record A) (u : ℝ) :
    c.test m E w ((c.D 0).coord m w.1 u) = c.test 0 (c.move m ⁻¹' E) w u := by
  let _ := (c.b m).letters_prob (c.calibrated m)
  let _ := (c.b 0).letters_prob (c.calibrated 0)
  let z := (w.1,(c.D 0).coord m w.1 u)
  have h (j : ℕ) (hj : (c.D m).s 0 ≤ j) :
      (c.b m).letters z j = (c.b 0).letters (w.1,u) j := by
    unfold Budget.letters z
    simp only [c.signal_shift m w.1 u j hj]
  exact suffix_same_real _ _ _ h {y | (z,y) ∈ E} (he.preimage measurable_prodMk_left) (hd z)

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


def date (m : ℕ) := (c.D 0).n m
def visibleScale (m : ℕ) (w : Record A) := ((c.D 0).block m).V w.1 (c.date m)
def smallScale (m : ℕ) := (recordLaw p q).real
  {w | c.visibleScale m w < (c.date m:ℝ)^(1/3:ℝ)}

def StartsBounded (B : ℝ) : Prop :=
  ∀ m, ∃ T : Test p q ι (c.date m), (c.D 0).Matches m (c.date m) T ∧
    (∀ y v, |T.W y v-1| ≤ B) ∧
    T.D * exp ((c.D m).R 0) * (c.D 0).initial.energy p q ≤
      C^2 * exp (C*(log (2+(c.date m:ℝ)))^2)

theorem open_estimate {B : ℝ} (hb : 0 ≤ B) (hT : c.StartsBounded B) (m : ℕ) :
    (∫ w, |(c.D (m+1)).opening w| ∂recordLaw p q) ≤
      exp (-(c.date m:ℝ)^(1/3:ℝ)/2) * (1 + C^2 * exp (C*(log (2+(c.date m:ℝ)))^2)) +
        B * c.smallScale m := by
  obtain ⟨T,⟨_,h⟩,hw,hE⟩ := hT m
  rw [ite_eq_right (show ¬c.date m < (c.D 0).n m from lt_irrefl _)] at h
  obtain ⟨r,ψ,hr,hp,hi,hn,hs,hl,hK,hL⟩ := h
  have hdate : (c.D (m+1)).s 0 = c.date m+1 := by
    rw [c.starts (m+1) 0,Nat.add_zero,(c.D 0).start]
    rfl
  have hu : ∀ᵐ w ∂recordLaw p q, (∫ u, c.density m w u) = 1 :=
    (show MeasurePreserving Prod.fst (recordLaw p q) (Measure.infinitePi p) from
      measurePreserving_fst).quasiMeasurePreserving.ae (c.a m).unit
  have hz (w : Record A) (u : ℝ) (h : u ∉ Set.Icc (-(c.D m).R 0) ((c.D m).R 0)) :
      c.density m w u = 0 := by
    unfold density
    rw [← (c.a m).initial w.1 w.2]
    exact (c.D m).initial.support w.1 w.2 u h
  have he (w : Record A) (v : ℝ) (y : A) :
      (c.D (m+1)).initial.f (Function.update w.1 (c.date m+1) v)
        (Function.update w.2 (c.date m+1) y) =
        spread (logBin ψ (fun j => {u | r.g u = j}) (r.g v)) (c.density m w) := by
    rw [(c.a (m+1)).initial,c.reset,hK,Function.update_self]
    exact congrArg (spread _) (c.density_past m w v)
  have hV (x : Scales) (v : ℝ) : ((c.D 0).block m).V (Function.update x (c.date m+1) v)
      (c.date m) = ((c.D 0).block m).V x (c.date m) :=
    ((c.D 0).block m).hscale _ (mem_Icc.mpr ⟨((c.D 0).block m).hsn,le_rfl⟩)
      _ _ fun j hj => Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hj)) _ _
  have hstep (w : Record A) (v u : ℝ) (y : A) :
      ((c.D (m+1)).block 0).L (Function.update w.1 (c.date m+1) v) u (c.date m+1) y =
        T.W y (exp (c.visibleScale m w+u)) := by
    rw [c.likelihood (m+1) 0,Nat.add_zero,hL,hV]
    rfl
  have htest := (c.D (m+1)).opening_bound_ae hdate T r hr hp hi hn hs hl hb hw
    (c.density_mass m).1 (c.density_mass m).2.1 (c.density_mass m).section_int
    (fun w => (c.a m).mass w.1) hu (c.seed_energy m).1 hz (V:=c.visibleScale m)
    ((((c.D 0).block m).hv _).comp measurable_fst) he hstep ((c.date m:ℝ)^(1/3:ℝ))
  refine htest.2.trans (add_le_add ?_ le_rfl)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (c.seed_energy m).2
    (mul_nonneg T.hd (exp_pos _).le)).trans hE)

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

/-- The full restarted probability of any admissible event is obtained by
    translating the hidden coordinate in the original probability space. -/
theorem event_shift (m : ℕ) {E : Set ((Scales × ℝ) × Letters A)} (he : c.admissible m E) :
    c.law m E = c.law 0 (c.move m ⁻¹' E) := by
  have h : (c.law m).real E = (c.law 0).real (c.move m ⁻¹' E) := by
    rw [c.law_eq m he.1,c.law_eq 0 (he.1.preimage (c.move_measurable m)),
      c.seed_trace m (c.test_bound m he.1) (c.test_past m he.2.2)]
    apply integral_congr_ae
    filter_upwards with w
    apply integral_congr_ae
    filter_upwards with u
    rw [c.test_shift m he.1 he.2.1 w u]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (c.law m) E),
    ← ENNReal.ofReal_toReal (measure_ne_top (c.law 0) (c.move m ⁻¹' E))]
  exact congrArg ENNReal.ofReal h

variable {B : Type*} [MeasurableSpace B]

theorem projected_shift (f : Scales → B) (hf : Measurable f) (hr : (c.R 0).Side f) (m : ℕ) :
    ((c.law 0).map (projected f)).map (sideDrop ((c.D m).s 0)) =
      (c.law m).map (sideDrop ((c.D m).s 0) ∘ projected f) := by
  let k := (c.D m).s 0
  let T := (sideDrop k) ∘ (projected (A:=A) f)
  have hg : Measurable (projected (A:=A) f) :=
    (hf.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have ht : Measurable T := (measurable_sideDrop _).comp hg
  rw [Measure.map_map (measurable_sideDrop _) hg]
  ext E he
  have ha : c.admissible m (T ⁻¹' E) := by
    refine ⟨he.preimage ht,?_,?_⟩
    · intro z y y' hy
      have heq : dropLetters k y = dropLetters k y' :=
        funext fun i => hy (k+i) (Nat.le_add_right _ _)
      simp only [T,Set.mem_preimage,Function.comp_apply,projected,sideDrop,heq]
    intro j _ x u y a b h
    simp only [T,Set.mem_preimage,Function.comp_apply,projected,hr j x a b h]
  rw [Measure.map_apply ht he,Measure.map_apply ht he,c.event_shift m ha]
  rfl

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

def SafeEventually : Prop :=
  ∀ᵐ z ∂c.law 0, ∀ᶠ k in atTop, (c.D 0).logSafe
    ((c.D 0).realized (z.1.1,z.2) z.1.2) k ((c.D 0).n k)
    (z.1.1,z.2) ((c.D 0).coord k z.1.1 z.1.2)

theorem loss_limit (hs : c.SafeEventually) :
    Tendsto (fun m => (c.law m).real (c.D m).everRejected) atTop (𝓝 0) := by
  have hz : c.law 0 (⋂ m, c.lateFailure m) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hs] with z h
    obtain ⟨m,hm⟩ := eventually_atTop.mp h
    intro he
    obtain ⟨k,hk,hf⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp he m)
    exact hf (hm k hk)
  have ht := tendsto_measure_iInter_atTop (μ := c.law 0)
    (fun m => (c.lateFailure_measurable m).nullMeasurableSet)
    c.lateFailure_antitone ⟨0,measure_ne_top _ _⟩
  rw [hz] at ht
  have hl := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => measureReal_nonneg) (fun m => ?_)
  unfold Measure.real
  rw [c.event_shift m (c.rejected_admissible m)]
  exact measureReal_mono (c.move_rejected_subset m) (measure_ne_top (c.law 0) _)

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

theorem law_legal (m : ℕ) : ∀ᵐ z ∂c.law m, z.2 ∈ legal q := by
  apply Measure.ae_compProd_of_ae_ae ((measurable_legal q).preimage measurable_snd)
  filter_upwards with z
  let _ := (c.b m).letters_prob (c.calibrated m)
  change ∀ᵐ y ∂Measure.infinitePi ((c.b m).letters z), ∀ j, q j {y j} ≠ 0
  apply ae_all_iff.mpr
  intro j
  have ha : ∀ᵐ a ∂q j, q j {a} ≠ 0 := ae_iff_of_countable.mpr (fun _ h => h)
  have hb : ∀ᵐ a ∂(c.b m).letters z j, q j {a} ≠ 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le ha
  exact (measurePreserving_eval_infinitePi ((c.b m).letters z) j).quasiMeasurePreserving.ae hb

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

theorem dates_grow : Tendsto (fun m => (c.D m).s 0) atTop atTop ∧
    Tendsto c.date atTop atTop := by
  have h : StrictMono (c.D 0).s := strictMono_nat_of_lt_succ fun m => by
    rw [(c.D 0).start]
    exact Nat.lt_succ_of_le ((c.D 0).block m).hsn
  have he : (fun m => (c.D m).s 0) = (c.D 0).s := funext fun m => c.starts m 0
  rw [he]
  exact ⟨h.tendsto_atTop,
    tendsto_atTop_mono (fun m => ((c.D 0).block m).hsn) h.tendsto_atTop⟩

theorem small_limit (hg : ∀ᵐ w ∂recordLaw p q, ∀ᶠ m in atTop,
    (c.date m:ℝ)^(1/3:ℝ) ≤ c.visibleScale m w) :
    Tendsto c.smallScale atTop (𝓝 0) := by
  let F := fun m => {w | c.visibleScale m w < (c.date m:ℝ)^(1/3:ℝ)}
  have hf (m : ℕ) : MeasurableSet (F m) := measurableSet_lt
    ((((c.D 0).block m).hv _).comp measurable_fst) measurable_const
  let U := fun m => ⋃ k ≥ m, F k
  have hu : Antitone U := by
    intro a b h w hw
    obtain ⟨k,hk,he⟩ := Set.mem_iUnion₂.mp hw
    exact Set.mem_iUnion₂.mpr ⟨k,h.trans hk,he⟩
  have hz : recordLaw p q (⋂ m, U m) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hg] with w hw
    obtain ⟨m,hm⟩ := eventually_atTop.mp hw
    intro h
    obtain ⟨k,hk,he⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp h m)
    exact (hm k hk).not_gt he
  have ht := tendsto_measure_iInter_atTop (μ := recordLaw p q)
    (fun _ => (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hf k).nullMeasurableSet)
    hu ⟨0,measure_ne_top _ _⟩
  rw [hz] at ht
  have hl := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => measureReal_nonneg) (fun m => measureReal_mono
      (show F m ⊆ U m from fun _ hw => Set.mem_iUnion₂.mpr ⟨m,le_rfl,hw⟩) (measure_ne_top _ _))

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
open Filter
open scoped Topology

/-- A single original-law eventual cap condition suffices. The proof constructs
the finite-event comparison and transports both observable and discarded events. -/
theorem absolute_continuity {M : ℝ} (hm : 0 ≤ M) (ht : c.StartsBounded M)
    (hg : ∀ᵐ w ∂recordLaw p q, ∀ᶠ m in atTop, (c.date m:ℝ)^(1/3:ℝ) ≤ c.visibleScale m w)
    (hs : c.SafeEventually)
    (ν : Measure B) [IsProbabilityMeasure ν] (Q : Kernel B (Letters A)) [IsMarkovKernel Q]
    (f : Scales → B) (hf : MeasurePreserving f (Measure.infinitePi p) ν)
    (hr : ∀ m, (c.R m).Side f)
    (hQ : ν ⊗ₘ Q = (c.law 0).map (projected f)) :
    (ν ⊗ₘ Q) ≪ ν.prod (Measure.infinitePi q) ∧
    ∀ᵐ v ∂ν, Q v ≪ Measure.infinitePi q ∧
      ∀ E, InCompletedTail (Q v) E → Q v E = 0 ∨ Q v Eᶜ = 0 := by
  have hC : 0 ≤ C := le_trans (by positivity) (c.b 0).hC
  have hopen := start_limit c.date c.dates_grow.2 hC hm
    (fun m => ∫ w, |(c.D m).opening w| ∂recordLaw p q) c.smallScale (c.small_limit hg)
    (fun _ => integral_nonneg fun _ => abs_nonneg _) (c.open_estimate hm ht)
  have hp : Measurable (projected (A:=A) f) :=
    (hf.measurable.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  apply chain_absolute_continuity ν Q _ c.D c.R c.b c.a c.calibrated f hf hr
    c.dates_grow.1 hopen (c.loss_limit hs)
  · exact Eventually.of_forall fun m => by
      rw [hQ]
      exact c.projected_shift f hf.measurable (hr 0) m
  rw [hQ]
  apply (ae_map_iff hp.aemeasurable ((measurable_legal q).preimage measurable_snd)).mpr
  exact c.law_legal 0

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
open Filter

theorem scales_preserved (m : ℕ) :
    MeasurePreserving (fun z => z.1.1) (c.law m) (Measure.infinitePi p) := by
  let F : ((Scales × ℝ) × Letters A) → Scales := fun z => z.1.1
  have hf : Measurable F := measurable_fst.comp measurable_fst
  have hw : MeasurePreserving Prod.fst (recordLaw p q) (Measure.infinitePi p) :=
    measurePreserving_fst
  refine ⟨hf,?_⟩
  ext E he
  change ((c.law m).map F) E = _
  rw [Measure.map_apply hf he]
  have h : (c.law m).real (F ⁻¹' E) = (Measure.infinitePi p).real E := by
    rw [c.law_eq m (he.preimage hf)]
    have hi : (∫ w : Record A, E.indicator (fun _ => (1:ℝ)) w.1 ∂recordLaw p q) =
        (Measure.infinitePi p).real E := by
      have hI : Measurable (E.indicator (fun _ => (1:ℝ))) := measurable_const.indicator he
      rw [← integral_map hw.measurable.aemeasurable (hI.aestronglyMeasurable),
        hw.map_eq,integral_indicator he]
      simp
    rw [← hi]
    apply integral_congr_ae
    filter_upwards [hw.quasiMeasurePreserving.ae (c.a m).unit] with w hu
    let _ := (c.b m).letters_prob (c.calibrated m)
    change (∫ u, (c.a m).g w.1 u *
      (Measure.infinitePi ((c.b m).letters (w.1,u))).real { _y | w.1 ∈ E }) = _
    by_cases hx : w.1 ∈ E
    · simp [hx, hu]
    · simp [hx]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (c.law m) (F ⁻¹' E)),
    ← ENNReal.ofReal_toReal (measure_ne_top (Measure.infinitePi p) E)]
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

variable [Countable A] [MeasurableSingletonClass A]
variable {B : Type*} [MeasurableSpace B]
open Filter
open scoped Topology

omit [Countable A] [MeasurableSingletonClass A] in
theorem later_drop (P T : Measure (B × Letters A)) (n : ℕ)
    (he : P.map (sideDrop n) = T.map (sideDrop n)) (k : ℕ) (hk : n ≤ k) :
    P.map (sideDrop k) = T.map (sideDrop k) := by
  have h : (sideDrop (A:=A) (B:=B) (k-n)) ∘ sideDrop n = sideDrop k := by
    funext z
    refine Prod.ext rfl ?_
    funext i
    change z.2 (n+((k-n)+i)) = z.2 (k+i)
    rw [← Nat.add_assoc,Nat.add_sub_of_le hk]
  rw [← h,← Measure.map_map (measurable_sideDrop _) (measurable_sideDrop _),
    ← Measure.map_map (measurable_sideDrop _) (measurable_sideDrop _),he]

/-- Only one projected suffix needs to match the target law. -/
theorem suffix_absolute_continuity {M : ℝ} (hm : 0 ≤ M) (ht : c.StartsBounded M)
    (hg : ∀ᵐ w ∂recordLaw p q, ∀ᶠ m in atTop, (c.date m:ℝ)^(1/3:ℝ) ≤ c.visibleScale m w)
    (hs : c.SafeEventually)
    (ν : Measure B) [IsProbabilityMeasure ν] (Q : Kernel B (Letters A)) [IsMarkovKernel Q]
    (f : Scales → B) (hf : MeasurePreserving f (Measure.infinitePi p) ν)
    (hr : ∀ m, (c.R m).Side f)
    (n : ℕ) (hlegal : ∀ᵐ z ∂(ν ⊗ₘ Q), z.2 ∈ legal q)
    (hQ : (ν ⊗ₘ Q).map (sideDrop n) = ((c.law 0).map (projected f)).map (sideDrop n)) :
    (ν ⊗ₘ Q) ≪ ν.prod (Measure.infinitePi q) ∧
    ∀ᵐ v ∂ν, Q v ≪ Measure.infinitePi q ∧
      ∀ E, InCompletedTail (Q v) E → Q v E = 0 ∨ Q v Eᶜ = 0 := by
  have hC : 0 ≤ C := le_trans (by positivity) (c.b 0).hC
  have hopen := start_limit c.date c.dates_grow.2 hC hm
    (fun m => ∫ w, |(c.D m).opening w| ∂recordLaw p q) c.smallScale (c.small_limit hg)
    (fun _ => integral_nonneg fun _ => abs_nonneg _) (c.open_estimate hm ht)
  apply chain_absolute_continuity ν Q hlegal c.D c.R c.b c.a c.calibrated f hf hr
    c.dates_grow.1 hopen (c.loss_limit hs)
  filter_upwards [c.dates_grow.1.eventually (eventually_ge_atTop n)] with m h
  rw [later_drop _ _ n hQ _ h]
  exact c.projected_shift f hf.measurable (hr 0) m

end Restarts
end FilterChain
end Irregular
end

#print axioms Irregular.suffix_same
#print axioms Irregular.suffix_same_real
#print axioms Irregular.eventTest_measurable
#print axioms Irregular.eventTest_bound
#print axioms Irregular.seed_event_full
#print axioms Irregular.seed_event
#print axioms Irregular.seed_event_pair
#print axioms Irregular.first_delta_bound_ae
#print axioms Irregular.FilterChain.opening_bound_ae
#print axioms Irregular.start_limit
#print axioms Irregular.FilterChain.Restarts.move_measurable
#print axioms Irregular.FilterChain.Restarts.coord_add
#print axioms Irregular.FilterChain.Restarts.coord_past
#print axioms Irregular.FilterChain.Restarts.signal_shift
#print axioms Irregular.FilterChain.Restarts.signal_past
#print axioms Irregular.FilterChain.Restarts.density_mass
#print axioms Irregular.FilterChain.Restarts.density_past
#print axioms Irregular.FilterChain.Restarts.seed_trace
#print axioms Irregular.FilterChain.Restarts.seed_energy
#print axioms Irregular.FilterChain.Restarts.lateFailure_measurable
#print axioms Irregular.FilterChain.Restarts.lateFailure_antitone
#print axioms Irregular.FilterChain.Restarts.realized_add
#print axioms Irregular.FilterChain.Restarts.charge_le
#print axioms Irregular.FilterChain.Restarts.safe_shift
#print axioms Irregular.FilterChain.Restarts.move_rejected_subset
#print axioms Irregular.FilterChain.Restarts.rejected_admissible
#print axioms Irregular.FilterChain.Restarts.event_test_bounded
#print axioms Irregular.FilterChain.Restarts.test_bound
#print axioms Irregular.FilterChain.Restarts.law_eq
#print axioms Irregular.FilterChain.Restarts.test_past
#print axioms Irregular.FilterChain.Restarts.test_shift
#print axioms Irregular.FilterChain.Restarts.open_estimate
#print axioms Irregular.FilterChain.Restarts.event_shift
#print axioms Irregular.FilterChain.Restarts.projected_shift
#print axioms Irregular.FilterChain.Restarts.loss_limit
#print axioms Irregular.FilterChain.Restarts.law_legal
#print axioms Irregular.FilterChain.Restarts.dates_grow
#print axioms Irregular.FilterChain.Restarts.small_limit
#print axioms Irregular.FilterChain.Restarts.absolute_continuity
#print axioms Irregular.FilterChain.Restarts.scales_preserved
#print axioms Irregular.FilterChain.Restarts.later_drop
#print axioms Irregular.FilterChain.Restarts.suffix_absolute_continuity
