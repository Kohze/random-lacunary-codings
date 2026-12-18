import RecoveryApplication
import PosteriorMarkov
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

def trivialTail {A : Type*} [MeasurableSpace A] (P : Measure (ℕ → A)) :=
  ∀ E, InCompletedTail P E → P E = 0 ∨ P Eᶜ = 0

variable {A S : Type*} [MeasurableSpace A] [MeasurableSpace S]
    (R : ℕ → Kernel S A) [∀ i, IsMarkovKernel (R i)]

def emissions (y : ℕ → S) (j : ℕ) := R j (y j)

instance emissions_prob (y : ℕ → S) (j : ℕ) :
    IsProbabilityMeasure (emissions R y j) := by unfold emissions; infer_instance

theorem emissions_m :
    Measurable (fun y => Measure.infinitePi (emissions R y)) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C:=fun E _ => Measurable (fun x => Measure.infinitePi (emissions R x) E))
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp))
    (by simp) ?_ (fun E he h => ?_) (fun u hd hu h => ?_)
  · rintro _ ⟨I,t,ht,rfl⟩
    have h (i : ℕ) (_ : i ∈ I) : MeasurableSet (t i) := ht i (Set.mem_univ i)
    simp_rw [Measure.infinitePi_pi _ h]
    exact Finset.measurable_fun_prod I fun i hi =>
      (Kernel.measurable_coe (R i) (h i hi)).comp (measurable_pi_apply i)
  · simpa [measure_compl he (measure_ne_top _ _)] using Measurable.const_sub h 1
  · simpa [measure_iUnion hd hu] using Measurable.tsum h

def stream := channelKernel (emissions R) (emissions_m R)

instance stream_prob : IsMarkovKernel (stream R) := by unfold stream; infer_instance

theorem stream_eq (y : ℕ → S) : stream R y = Measure.infinitePi (emissions R y) := rfl

theorem stream_cut (n : ℕ) (x y : ℕ → S) (h : ∀ i ≥ n, x i = y i) :
    (stream R x).map (dropLetters n) = (stream R y).map (dropLetters n) := by
  rw [stream_eq,stream_eq]
  exact suffix_same _ _ n fun i hi => congrArg (R i) (h i hi)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {A S : Type*} [MeasurableSpace A] [MeasurableSpace S]
    (R : ℕ → Kernel S A) [∀ i, IsMarkovKernel (R i)]
    (ν : Measure (ℕ → S)) [IsProbabilityMeasure ν]

theorem certain_of_trivial {P : Measure (ℕ → S)} [IsProbabilityMeasure P]
    (h : trivialTail P) {E : Set (ℕ → S)} (ht : InCompletedTail P E) :
    ∀ᵐ y ∂P, y ∈ E ↔ 0 < P E := by
  rcases h E ht with hz|hz
  · filter_upwards [show ∀ᵐ y ∂P, y ∉ E from ae_iff.mpr (by simp only [not_not]; exact hz)] with y hy
    simp [hz,hy]
  have he : ∀ᵐ y ∂P, y ∈ E := ae_iff.mpr hz
  have hh : P E = 1 := by
    rw [measure_congr (show E =ᵐ[P] Set.univ from he.mono fun _ hy =>
      propext ⟨fun _ => trivial,fun _ => hy⟩),measure_univ]
  exact he.mono fun _ hy => iff_of_true hy (by simp [hh])

theorem stream_trivial (hv : trivialTail ν) : trivialTail (stream R ∘ₘ ν) := by
  intro E ht
  choose D hd he using ht
  let T := fun n => dropLetters n ⁻¹' D n
  have hm (n : ℕ) : Measurable (dropLetters (A:=A) n) :=
    Measurable.of_eval fun i => measurable_pi_apply (n+i)
  have ht' (n : ℕ) : MeasurableSet (T n) := (hd n).preimage (hm n)
  have ha : ∀ᵐ y ∂ν, ∀ n, E =ᵐ[stream R y] T n :=
    ae_all_iff.mpr (fun n => Measure.ae_ae_of_ae_comp (he n))
  let U := {y | 0 < stream R y (T 0)}
  have hu : InCompletedTail ν U := by
    intro n
    let f := fun y : ℕ → S => (fun j : ℕ => y (j-n))
    have hf : Measurable f := Measurable.of_eval fun j => measurable_pi_apply (j-n)
    refine ⟨{y | 0 < stream R (f y) (T n)},measurableSet_lt measurable_const
      ((Kernel.measurable_coe _ (ht' n)).comp hf),?_⟩
    filter_upwards [ha] with y hy
    have hc := stream_cut R n y (f (dropLetters n y)) fun j hj => by
      simp [f,dropLetters,Nat.add_sub_of_le hj]
    have he' := congrArg (fun P : Measure (ℕ → A) => P (D n)) hc
    simp only [Measure.map_apply (hm n) (hd n)] at he'
    change (0 < stream R y (T 0)) = (0 < stream R (f (dropLetters n y)) (T n))
    rw [measure_congr ((hy 0).symm.trans (hy n))]
    exact congrArg (0 < ·) he'
  have hh : ∀ᵐ x ∂(stream R ∘ₘ ν), x ∈ T 0 ↔ 0 < ν U := by
    apply Measure.ae_comp_of_ae_ae
    · by_cases h : 0 < ν U
      · simp only [h,iff_true];exact ht' 0
      simp only [h,iff_false];exact (ht' 0).compl
    filter_upwards [ha,certain_of_trivial hv hu] with y hy hy'
    have he' : InCompletedTail (Measure.infinitePi (emissions R y)) E :=
      fun n => ⟨D n,hd n,hy n⟩
    change 0 < stream R y (T 0) ↔ _ at hy'
    rw [measure_congr (hy 0).symm] at hy'
    filter_upwards [hy 0,Recovery.certain _ he'] with x hx hx'
    exact (iff_of_eq hx.symm).trans (hx'.trans hy')
  by_cases h : 0 < ν U
  · exact Or.inr (ae_iff.mp (show ∀ᵐ x ∂(stream R ∘ₘ ν), x ∈ E from
      (hh.and (he 0)).mono fun _ hu => hu.2.mpr (hu.1.mpr h)))
  have hn : ∀ᵐ x ∂(stream R ∘ₘ ν), x ∉ E :=
    (hh.and (he 0)).mono fun _ hu hv' => h (hu.1.mp (hu.2.mp hv'))
  simp only [ae_iff,not_not] at hn
  exact Or.inl hn

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S : Type*} [MeasurableSpace S]
    (R : ℕ → Kernel S ℝ) [∀ i, IsMarkovKernel (R i)]
    (ν : Measure (ℕ → S)) [IsProbabilityMeasure ν]

def diffuses := ∀ᵐ y ∂ν, Nonempty (Spread (emissions R y))

omit [IsProbabilityMeasure ν] in
theorem mean_mixture (hd : diffuses R ν) {f : Scales × ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1/2) (ha : additiveEvent f) :
    InCompletedTail (stream R ∘ₘ ν) {x | 0 < box f 0 1 (x,0)} := by
  intro n
  let k := fun y : Scales => clean n (fun i => y (i-n))
  have hk : Measurable k := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ≤ n
    · simp only [k,clean,ite_eq_left hi];exact measurable_const
    simp only [k,clean,ite_eq_right hi];exact measurable_pi_apply _
  refine ⟨{x | 0 < box f 0 1 (k x,0)},measurableSet_lt measurable_const
    ((box_m hf 0 1).comp (hk.prodMk measurable_const)),?_⟩
  have hm : Measurable (dropLetters (A:=ℝ) n) :=
    Measurable.of_eval fun i => measurable_pi_apply (n+i)
  apply Measure.ae_comp_of_ae_ae
  · have h1 : MeasurableSet {x : Scales | 0 < box f 0 1 (x,0)} :=
      measurableSet_lt measurable_const ((box_m hf 0 1).comp (measurable_id.prodMk measurable_const))
    have h2 := h1.preimage (hk.comp hm)
    convert (h1.inter h2).union (h1.compl.inter h2.compl) using 1
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,
      Set.mem_preimage,Function.comp_apply,eq_iff_iff]
    tauto
  filter_upwards [hd] with y hy
  obtain ⟨d⟩ := hy
  rw [stream_eq]
  filter_upwards [every_length _ d hf hb ha] with x hx
  have he : k (dropLetters n x) = clean n x := by
    ext i
    by_cases hi : i ≤ n
    · simp [k,clean,hi]
    simp [k,clean,hi,dropLetters,Nat.add_sub_of_le (le_of_not_ge hi)]
  obtain ⟨s,hs⟩ := orbit_clean (box_additive ha 0 1) x n 0
  change (0 < box f 0 1 (x,0)) = (0 < box f 0 1 (k (dropLetters n x),0))
  rw [he,hs,hx s]


end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S : Type*} [MeasurableSpace S]
    (R : ℕ → Kernel S ℝ) [∀ i, IsMarkovKernel (R i)]
    (ν : Measure (ℕ → S)) [IsProbabilityMeasure ν]


variable {m : Measure ℝ} (l : BandLaw m)

include l in
theorem mixed_constant (hv : trivialTail ν) (hd : diffuses R ν)
    (hac : ∀ᵐ y ∂ν, emissions R y 1 ≪ m)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {U : Set (Scales × ℝ)} (hm : MeasurableSet U)
    (hu : ∀ (n : ℕ) x u v t, (refresh n x v,t) ∈ U ↔ (refresh n x u,t+(stepLog n v-stepLog n u)) ∈ U) :
    ∃ b : Prop, ∀ᵐ z ∂(stream R ∘ₘ ν).prod μ, z ∈ U ↔ b := by
  let g := U.indicator (fun _ => (1:ℝ)/2)
  have hg : Measurable g := measurable_const.indicator hm
  have hg' (z) : |g z| ≤ 1/2 := by
    by_cases h : z ∈ U <;> simp [g,h]
  have hga : additiveEvent g := by
    intro n x u v t
    simp only [g,Set.indicator,hu n x u v]
  let F := {x : Scales | 0 < box g 0 1 (x,0)}
  let P := stream R ∘ₘ ν
  let b := 0 < P F
  have hF : InCompletedTail P F := mean_mixture R ν hd hg hg' hga
  have hh : ∀ᵐ y ∂ν, ∀ᵐ x ∂stream R y, x ∈ F ↔ b :=
    Measure.ae_ae_of_ae_comp (certain_of_trivial (stream_trivial R ν hv) hF)
  have ht (w : ℝ) : ∀ᵐ x ∂P, (x,w) ∈ U ↔ b := by
    apply Measure.ae_comp_of_ae_ae
    · by_cases h : b
      · simp only [h,iff_true]; exact hm.preimage measurable_prodMk_right
      simp only [h,iff_false]; exact (hm.preimage measurable_prodMk_right).compl
    filter_upwards [hd,hac,hh] with y hy h1 h2
    obtain ⟨d⟩ := hy
    rw [stream_eq] at h2 ⊢
    have he : 0 < Measure.infinitePi (emissions R y) F ↔ b := by
      by_cases hb : b
      · have hp : ∀ᵐ x ∂Measure.infinitePi (emissions R y), x ∈ F := h2.mono fun _ h => h.mpr hb
        have heq : F =ᵐ[Measure.infinitePi (emissions R y)] Set.univ :=
          hp.mono fun _ h => propext ⟨fun _ => trivial,fun _ => h⟩
        rw [measure_congr heq,measure_univ]
        exact iff_of_true (by simp) hb
      have hp : ∀ᵐ x ∂Measure.infinitePi (emissions R y), x ∉ F :=
        h2.mono fun _ h ha => hb (h.mp ha)
      simp only [ae_iff,not_not] at hp
      change Measure.infinitePi (emissions R y) F = 0 at hp
      simp [hp,hb]
    filter_upwards [fixed_start _ d hg hg' hga l h1 w] with x hx
    refine Iff.trans ?_ (hx.trans he)
    by_cases h : (x,w) ∈ U <;> simp [g,h]
  have he : ∀ᵐ z ∂μ.prod P, (z.2,z.1) ∈ U ↔ b := by
    have hs : MeasurableSet {z : ℝ × Scales | (z.2,z.1) ∈ U ↔ b} := by
      by_cases h : b
      · simp only [h,iff_true]; exact measurable_swap hm
      simp only [h,iff_false]; exact (measurable_swap hm).compl
    exact (Measure.ae_prod_iff_ae_ae hs).mpr (ae_of_all _ ht)
  exact ⟨b,Measure.measurePreserving_swap.quasiMeasurePreserving.ae he⟩

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S : Type*} [MeasurableSpace S]
    (R : ℕ → Kernel S ℝ) [∀ i, IsMarkovKernel (R i)]
    (ν : Measure (ℕ → S)) [IsProbabilityMeasure ν]


variable {m : Measure ℝ} (l : BandLaw m)

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)


include l in
theorem mixed_drift (hv : trivialTail ν) (hd : diffuses R ν)
    (hac : ∀ᵐ y ∂ν, ∀ i, emissions R y i ≪ m)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {U : Set (Letters A)}
    (ht : InCompletedTail (((stream R ∘ₘ ν).prod μ ⊗ₘ cOut b O hq).map Prod.snd) U) :
    let Q := ((stream R ∘ₘ ν).prod μ ⊗ₘ cOut b O hq).map Prod.snd
    Q U = 0 ∨ Q Uᶜ = 0 := by
  let P := (stream R ∘ₘ ν).prod μ
  let H := cOut b O hq
  have hg : ∀ᵐ z ∂P, canon z = z := by
    have h : ∀ᵐ x ∂stream R ∘ₘ ν, ∀ i, 0 < x i := by
      apply Measure.ae_comp_of_ae_ae
      · simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
      filter_upwards [hac] with y hy
      rw [stream_eq]
      exact ae_all_iff.mpr fun i => (measurePreserving_eval_infinitePi (emissions R y) i).quasiMeasurePreserving.ae
        ((hy i).ae_le (l.positive.mono fun _ h' => h'.1))
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h] with z hz
    exact Prod.ext (funext fun i => exp_log (hz i)) rfl
  obtain ⟨F,hm,hh,he⟩ := drift_model b O hq P hg ht
  obtain ⟨c,hc⟩ := mixed_constant R ν l hv hd (hac.mono fun _ h => h 1) μ hm hh
  have hfst : MeasurePreserving Prod.fst (P ⊗ₘ H) P :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  obtain ⟨D,hD,heq⟩ := ht 0
  let T := dropLetters 0 ⁻¹' D
  have hT : MeasurableSet T := hD.preimage (Measurable.of_eval fun i => measurable_pi_apply (0+i))
  have hs : ∀ᵐ y ∂(P ⊗ₘ H).map Prod.snd, y ∈ T ↔ c := by
    rw [ae_map_iff measurable_snd.aemeasurable (show MeasurableSet {y | y ∈ T ↔ c} by
      by_cases h : c
      · simp only [h,iff_true];exact hT
      simp only [h,iff_false];exact hT.compl)]
    filter_upwards [he,hfst.quasiMeasurePreserving.ae hc,
      ae_of_ae_map measurable_snd.aemeasurable heq] with z hz hz' hz''
    exact (iff_of_eq hz''.symm).trans (hz.symm.trans hz')
  by_cases h : c
  · right
    exact ae_iff.mp (show ∀ᵐ y ∂(P ⊗ₘ H).map Prod.snd, y ∈ U from
      (hs.and heq).mono fun _ hy => hy.2.mpr (hy.1.mpr h))
  left
  have hn : ∀ᵐ y ∂(P ⊗ₘ H).map Prod.snd, y ∉ U :=
    (hs.and heq).mono fun _ hy hu => h (hy.1.mp (hy.2.mp hu))
  simp only [ae_iff,not_not] at hn
  exact hn

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open scoped Topology
open SequenceLaw FilterChain RowModel Rows Recovery Observer

def centered (c : ℕ → ℝ) (L : Scales → ℝ) (x : Scales) :=
  Tendsto (fun j => total x j - c j) atTop (𝓝 (L x))

theorem resample_center {c : ℕ → ℝ} {x : Scales} {u : ℝ} {L : Scales → ℝ}
    (hx : centered c L x) (hu : centered c L (Function.update x 1 u)) :
    L (Function.update x 1 u) = L x-log (x 1)+log u := by
  apply tendsto_nhds_unique hu
  refine (((hx.sub_const _).add_const _)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h₁ : (1:ℕ) ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl,hn⟩
  have h (y : Scales) := sum_erase_add (Icc 1 n) (fun i => log (y i)) h₁
  have he : (∑ i ∈ (Icc 1 n).erase 1, log (Function.update x 1 u i)) =
      ∑ i ∈ (Icc 1 n).erase 1, log (x i) := sum_congr rfl fun i hi => by
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  unfold total
  rw [← h x,← h (Function.update x 1 u),Function.update_self,he]
  ring

variable {m : Measure ℝ} {c : ℕ → ℝ}
variable (l : BandLaw m) (q : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (q i)]

include l in
theorem transfer {L : Scales → ℝ} (hL : Measurable L)
    (hc : ∀ᵐ x ∂Measure.infinitePi q, centered c L x)
    (ha : q 1 ≪ m)
    {S : Set (Scales × ℝ)} (hs : MeasurableSet S)
    (hz : ∀ᵐ x ∂Measure.infinitePi q, volume (Prod.mk x ⁻¹' S) = 0)
    (ht : ∀ (x : Scales) u t, (Function.update x 1 u,t) ∈ S → (x,t) ∈ S)
    (w : ℝ) :
    ∀ᵐ x ∂Measure.infinitePi q, (x,w+L x) ∉ S := by
  let P := Measure.infinitePi q
  have hg := resample_letter q 1
  have hu := Measure.ae_ae_of_ae_prod (hg.quasiMeasurePreserving.ae hc)
  have hm : MeasurableSet {x | (x,w+L x) ∉ S} :=
    (measurable_id.prodMk (measurable_const.add hL)) hs.compl
  change ∀ᵐ x ∂P, (x,w+L x) ∉ S
  rw [← show (P.prod (q 1)).map (fun z => Function.update z.1 1 z.2) = P from hg.map_eq,
    ae_map_iff hg.measurable.aemeasurable hm]
  apply (Measure.ae_prod_iff_ae_ae (hm.preimage hg.measurable)).mpr
  filter_upwards [hc,hz,hu] with x hx hx' hu'
  let a := w+L x-log (x 1)
  have hn : ∀ᵐ u ∂q 1, log u+a ∉ Prod.mk x ⁻¹' S :=
    ha.ae_le (shifted_log_avoids l (hs.preimage measurable_prodMk_left) hx' a)
  filter_upwards [hu',hn] with u hh h
  have he : w+L (Function.update x 1 u) = log u+a := by
    rw [resample_center hx hh]
    unfold a
    ring
  change (Function.update x 1 u,w+L (Function.update x 1 u)) ∉ S
  rw [he]
  exact fun e => h (ht _ _ _ e)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S : Type*} [MeasurableSpace S]
    (R : ℕ → Kernel S ℝ) [∀ i, IsMarkovKernel (R i)]
    (ν : Measure (ℕ → S)) [IsProbabilityMeasure ν]

theorem mixture_section (hv : trivialTail ν)
    {F : Set (Scales × ℝ)} (hm : MeasurableSet F) (hs : stable F) :
    ∃ E : Set ℝ, MeasurableSet E ∧ ∀ᵐ x ∂(stream R ∘ₘ ν),
      ∀ᵐ t ∂volume, (x,t) ∈ F ↔ t ∈ E := by
  let P := (stream R ∘ₘ ν)
  let E := {t : ℝ | 0 < P {x | (x,t) ∈ F}}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_measure_prodMk_right hm)
  refine ⟨E,hE,?_⟩
  have h : ∀ᵐ z ∂(volume : Measure ℝ).prod P, (z.2,z.1) ∈ F ↔ z.1 ∈ E := by
    have h₁ : MeasurableSet {z : ℝ × Scales | (z.2,z.1) ∈ F ↔ z.1 ∈ E} :=
      by
        convert ((measurable_swap hm).inter (measurable_fst hE)).union
          ((measurable_swap hm).compl.inter (measurable_fst hE).compl) using 1
        ext z
        simp [Set.mem_preimage]
        tauto
    apply (Measure.ae_prod_iff_ae_ae h₁).mpr
    exact ae_of_all _ fun t => certain_of_trivial (stream_trivial R ν hv) (section_tail hm hs _ t)
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)


variable {m : Measure ℝ} (l : BandLaw m)
    {c : ℕ → ℝ} {L : Scales → ℝ}

include l in
theorem mixture_avoid (hL : Measurable L)
    (hc : ∀ᵐ x ∂stream R ∘ₘ ν, centered c L x)
    (ha : ∀ᵐ y ∂ν, emissions R y 1 ≪ m)
    {D : Set (Scales × ℝ)} (hs : MeasurableSet D)
    (hz : ∀ᵐ x ∂stream R ∘ₘ ν, volume (Prod.mk x ⁻¹' D) = 0)
    (ht : ∀ (x : Scales) u t, (Function.update x 1 u,t) ∈ D → (x,t) ∈ D)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂(stream R ∘ₘ ν).prod μ, (z.1,z.2+L z.1) ∉ D := by
  have h : ∀ᵐ z ∂μ.prod (stream R ∘ₘ ν), (z.2,z.1+L z.2) ∉ D := by
    have hg : Measurable (fun z : ℝ × Scales => (z.2,z.1+L z.2)) :=
      measurable_snd.prodMk (measurable_fst.add (hL.comp measurable_snd))
    apply (Measure.ae_prod_iff_ae_ae (hg hs.compl)).mpr
    refine ae_of_all _ fun w => ?_
    apply Measure.ae_comp_of_ae_ae
    · exact (measurable_id.prodMk (measurable_const.add hL)) hs.compl
    filter_upwards [ha,Measure.ae_ae_of_ae_comp hc,Measure.ae_ae_of_ae_comp hz] with y hy hy' hy''
    rw [stream_eq] at hy' hy'' ⊢
    exact transfer l _ hL hy' hy hs hy'' ht w
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h

include l in
theorem mixture_density (hL : Measurable L)
    (hc : ∀ᵐ x ∂stream R ∘ₘ ν, centered c L x)
    (ha : ∀ᵐ y ∂ν, emissions R y 1 ≪ m)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((stream R ∘ₘ ν).prod μ).map (fun z => z.2+L z.1) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun D hs hz => ?_
  have hh := mixture_avoid R ν l hL hc ha (measurable_snd hs)
    (ae_of_all _ fun _ => hz) (fun _ _ _ h => h) μ
  rw [Measure.map_apply (show Measurable (fun z : Scales × ℝ => z.2+L z.1) from measurable_snd.add (hL.comp measurable_fst)) hs]
  simp only [ae_iff,not_not] at hh
  exact hh

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S : Type*} [MeasurableSpace S]
    (R : ℕ → Kernel S ℝ) [∀ i, IsMarkovKernel (R i)]
    (ν : Measure (ℕ → S)) [IsProbabilityMeasure ν]


variable {m : Measure ℝ} (l : BandLaw m) {c : ℕ → ℝ}
include l in
theorem mixture_stable (hv : trivialTail ν) {L : Scales → ℝ} (hL : Measurable L)
    (hc : ∀ᵐ x ∂stream R ∘ₘ ν, centered c L x)
    (ha : ∀ᵐ y ∂ν, emissions R y 1 ≪ m)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {F : Set (Scales × ℝ)} (hm : MeasurableSet F) (hs : stable F) :
    ∃ E : Set ℝ, MeasurableSet E ∧ ∀ᵐ z ∂((stream R ∘ₘ ν)).prod μ,
      (z.1,z.2+L z.1) ∈ F ↔ z.2+L z.1 ∈ E := by
  obtain ⟨E,hE,he⟩ := mixture_section R ν hv hm hs
  let D := {z : Scales × ℝ | ¬ (z ∈ F ↔ z.2 ∈ E)}
  have hS : MeasurableSet D := by
    change MeasurableSet {z : Scales × ℝ | z ∈ F ↔ z.2 ∈ E}ᶜ
    apply MeasurableSet.compl
    convert (hm.inter (measurable_snd hE)).union
      (hm.compl.inter (measurable_snd hE).compl) using 1
    ext z
    simp [Set.mem_preimage]
    tauto
  have hz : ∀ᵐ x ∂(stream R ∘ₘ ν), volume (Prod.mk x ⁻¹' D) = 0 :=
    he.mono fun _ hx => ae_iff.mp hx
  have ht : ∀ (x : Scales) u t, (Function.update x 1 u,t) ∈ D → (x,t) ∈ D := by
    intro x u t h e
    exact h ((hs 2 _ x t (fun i hi => Function.update_of_ne (by omega : i ≠ 1) _ _)).trans e)
  have he' := mixture_avoid R ν l hL hc ha hS hz ht μ
  exact ⟨E,hE,he'.mono fun _ hz' => not_not.mp hz'⟩

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)



theorem mixture_upper (hv : trivialTail ν)
    {L : Scales → ℝ} (hL : Measurable L)
    (hc : ∀ᵐ x ∂stream R ∘ₘ ν, centered c L x)
    (ha : ∀ᵐ y ∂ν, emissions R y 1 ≪ m)
    (hg : ∀ᵐ x ∂stream R ∘ₘ ν, goodPath l.H x)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {U : Set (Letters A)}
    (ht : InCompletedTail (((stream R ∘ₘ ν).prod μ ⊗ₘ cOut b O hq).map Prod.snd) U) :
    ∃ E : Set ℝ, MeasurableSet E ∧
      {z : Physical A | z.1.2+L z.1.1 ∈ E} =ᵐ[(stream R ∘ₘ ν).prod μ ⊗ₘ cOut b O hq]
        Prod.snd ⁻¹' U := by
  let P := (stream R ∘ₘ ν).prod μ
  let H := cOut b O hq
  let Z := fun z : Scales × ℝ => z.2 + L z.1
  have hm : Measurable Z := measurable_snd.add (hL.comp measurable_fst)
  have hx : ∀ᵐ z ∂P, Tendsto (fun j => z.2 + total z.1 j - c j) atTop (𝓝 (Z z)) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hc] with z hz
    have hs : centered c L z.1 := hz
    simpa only [← add_sub_assoc] using (hs.const_add z.2)
  obtain ⟨F,hF,hs,hf⟩ := event_model b O hq P Z hm
    (measurePreserving_fst.quasiMeasurePreserving.ae hg) hx ht
  obtain ⟨E,hE,he⟩ := mixture_stable R ν l hv hL hc ha μ hF hs
  have h : MeasurePreserving Prod.fst (P ⊗ₘ H) P :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  refine ⟨E,hE,?_⟩
  filter_upwards [hf,h.quasiMeasurePreserving.ae he] with z hz hz'
  exact propext (hz'.symm.trans hz)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]


def repack (i : S) (j : ℕ) : Binning (M i) κ :=
  ⟨(p j).g,(p j).T,(p j).count,(p j).hg,(p j).ht⟩

variable [MeasurableSpace κ] [StandardBorelSpace κ] (y : ℕ → S)

def sizes (w : ℕ → κ) (j : ℕ) := cellSize (repack p M (y j)) j (w j)

def costs (j : ℕ) := collision (repack p M (y j)) j

theorem mass_path (hd : ¬ Summable (costs p M y)) :
    ∀ᵐ x ∂Measure.infinitePi (fun j => M (y j)),
      ¬ Summable fun j => sizes p M y (packet p x) j ^ 2 := by
  let P := Measure.infinitePi (fun j => M (y j))
  let f := fun (j : ℕ) (u : ℝ) => cellSize (repack p M (y j)) j ((p j).g u) ^ 2
  let Y := fun j (x : Scales) => f j (x j)
  have hf (j : ℕ) : Measurable (f j) := bin_m (p j) (fun i => cellSize (repack p M (y j)) j i ^ 2)
  have hi : iIndepFun Y P := iIndepFun_infinitePi (X:=f) hf
  have hm (j) : Measurable (Y j) := (hf j).comp (measurable_pi_apply _)
  have hb (j : ℕ) (x : Scales) : Y j x ∈ Set.Icc (0:ℝ) 1 := by
    have h : cellSize (repack p M (y j)) j ((p j).g (x j)) ≤ 1 := measureReal_le_one
    have h' : 0 ≤ cellSize (repack p M (y j)) j ((p j).g (x j)) := measureReal_nonneg
    exact ⟨sq_nonneg _,by unfold Y f;nlinarith⟩
  refine divergence_ae hm hi hb ?_
  intro ht
  apply hd
  refine ht.congr ?_
  intro j
  have he : (∫ x, Y j x ∂P) = ∫ u, f j u ∂M (y j) := by
    have hj := measurePreserving_eval_infinitePi (fun j => M (y j)) j
    have h := integral_map (μ:=P) hj.measurable.aemeasurable (hf j).aestronglyMeasurable
    rw [hj.map_eq] at h
    exact h.symm
  exact he.trans (cube_mean (repack p M (y j)) j)

theorem cap_path (ha : ∀ i, M i ≪ m) (r : Resets) {C : ℝ} (hC : 0 < C) (hs : countCap p r C)
    (hd : ¬ Summable fun k => exp (-2*r.g (r.s k))) :
    ¬ Summable (costs p M y) := by
  intro ht
  apply hd
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) ?_
    ((ht.comp_injective r.mono.injective).mul_left (8*C^2))
  intro k
  let j := r.s k
  let g := r.g j
  obtain ⟨s,h₁,h₂⟩ := hs k
  have hw : (s.card:ℝ)*(exp (-g)/C) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hC,one_mul]
    have hh := mul_le_mul_of_nonneg_right h₂ (exp_pos (-g)).le
    change _ ≤ C*exp g * exp (-g) at hh
    rwa [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one] at hh
  have hm' := cell_mean (repack p M (y j)) j s ((ha (y j)).ae_le h₁) (by positivity) hw
  change exp (-2*g) ≤ 8*C^2*costs p M y j
  unfold costs
  rw [← cube_mean (repack p M (y j)) j,show -2*g = -g + -g by ring,exp_add]
  rw [div_pow,div_le_iff₀ (sq_pos_of_ne_zero hC.ne')] at hm'
  linarith

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

def raw : Kernel S ℝ := ⟨M,measurable_of_countable _⟩

instance raw_markov : IsMarkovKernel (raw M) := ⟨fun i => show IsProbabilityMeasure (M i) by infer_instance⟩

def source := stream (fun _ => raw M)

instance source_prob : IsMarkovKernel (source M) := by unfold source; infer_instance

def pairBin (j : ℕ) : Kernel (κ × S) ℝ :=
  ⟨fun z => condDistrib id (p j).g (M z.2) z.1,measurable_of_countable _⟩

instance pairBin_prob (j : ℕ) : IsMarkovKernel (pairBin p M j) := by
  constructor
  intro z
  change IsProbabilityMeasure (condDistrib id (p j).g (M z.2) z.1)
  infer_instance

def byReport (w : ℕ → κ) (j : ℕ) : Kernel S ℝ :=
  (pairBin p M j).comap (Prod.mk (w j)) measurable_prodMk_left

instance byReport_prob (w : ℕ → κ) (j : ℕ) : IsMarkovKernel (byReport p M w j) := by
  unfold byReport
  infer_instance

def both : Kernel ((ℕ → κ) × (ℕ → S)) Scales :=
  (stream (pairBin p M)).comap (fun z j => (z.1 j,z.2 j)) (by fun_prop)

instance both_prob : IsMarkovKernel (both p M) := by unfold both; infer_instance

theorem both_eq (w : ℕ → κ) (y : ℕ → S) :
    both p M (w,y) = stream (byReport p M w) y := rfl

theorem both_cells (w : ℕ → κ) (y : ℕ → S) :
    both p M (w,y) = Measure.infinitePi (fun j => cellLaw (repack p M (y j)) j w) := rfl

theorem sizes_ac (w : ℕ → κ) (y : ℕ → S) (j : ℕ) (hp : 0 < sizes p M y w j) :
    emissions (byReport p M w) y j ≪ M (y j) := by
  let g := (p j).g
  have hg : Measurable g := bin_m (p j) id
  have hn : (M (y j)).map g {w j} ≠ 0 := by
    intro hz
    change 0 < ((M (y j)).map g {w j}).toReal at hp
    simp [hz] at hp
  refine Measure.AbsolutelyContinuous.mk fun D hs hS => ?_
  change condDistrib id g (M (y j)) (w j) D = 0
  rw [condDistrib_apply_of_ne_zero hg measurable_id _ hn,
    Measure.map_apply (hg.prodMk measurable_id) ((measurableSet_singleton _).prod hs),
    measure_mono_null (show (fun x => (g x,id x)) ⁻¹' ({w j} ×ˢ D) ⊆ D from
      fun _ hx => hx.2) hS,mul_zero]

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

variable (y : ℕ → S)

omit [Countable κ] [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] [StandardBorelSpace κ] in
theorem refresh_path (j : ℕ) :
    ((Measure.infinitePi (fun i : ℕ => M (y i))) ⊗ₘ
      (cellLaw (repack p M (y j)) j).comap (packet p) (packet_m p)).map
      (fun z => (packet p z.1,Function.update z.1 j z.2)) =
    (Measure.infinitePi (fun i : ℕ => M (y i))).map (fun x => (packet p x,x)) := by
  have h := resample_letter (fun i : ℕ => M (y i)) j
  let f := fun z : Scales × ℝ => (packet p z.1,Function.update z.1 j z.2)
  have hf : Measurable f := ((packet_m p).comp measurable_fst).prodMk measurable_update'
  have hg : Measurable (fun x => (packet p x,x)) := (packet_m p).prodMk measurable_id
  ext s hs
  have hh := Kernel.measurable_kernel_prodMk_left
    (κ:=(cellLaw (repack p M (y j)) j).comap (packet p) (packet_m p)) (hs.preimage hf)
  rw [Measure.map_apply hf hs,Measure.compProd_apply (hs.preimage hf),
    ← h.lintegral_comp hh,lintegral_prod _ ?_,
    Measure.map_apply hg hs,← h.measure_preimage (hs.preimage hg).nullMeasurableSet,
    Measure.prod_apply ((hs.preimage hg).preimage h.measurable)]
  · exact lintegral_congr fun x => resample_cell (repack p M (y j)) j x hs
  · exact (hh.comp h.measurable).aemeasurable


omit [Countable κ] [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] [StandardBorelSpace κ] in
theorem conditional_path {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    {K : Kernel (ℕ → κ) Scales} [IsMarkovKernel K]
    (hk : ν ⊗ₘ K = (Measure.infinitePi (fun i : ℕ => M (y i))).map (fun x => (packet p x,x))) :
    ∀ᵐ w ∂ν, K w = Measure.infinitePi (fun j => cellLaw (repack p M (y j)) j w) := by
  have h (j : ℕ) : ∀ᵐ w ∂ν,
      ((K w).prod (cellLaw (repack p M (y j)) j w)).map (fun z => Function.update z.1 j z.2) = K w := by
    let f := fun z : Scales × ℝ => Function.update z.1 j z.2
    have hm : Measurable f := measurable_update'
    have he : ν ⊗ₘ (K.prod (cellLaw (repack p M (y j)) j)).map f = ν ⊗ₘ K := by
      rw [Measure.compProd_map hm,extend_indep (packet_m p) hk,
        Measure.map_map (measurable_id.prodMap hm)
        (show Measurable (fun z : Scales × ℝ => (packet p z.1,z)) from
          ((packet_m p).comp measurable_fst).prodMk measurable_id),hk]
      exact refresh_path p M y j
    filter_upwards [Kernel.ae_eq_of_compProd_eq he] with w hw
    rwa [Kernel.map_apply _ hm,Kernel.prod_apply] at hw
  filter_upwards [ae_all_iff.mpr h] with w hw
  exact refresh_product _ hw


theorem fixed_path :
    (source M y).map (packet p) ⊗ₘ (both p M).comap (fun w => (w,y)) measurable_prodMk_right =
    (source M y).map (fun x => (packet p x,x)) := by
  let ν := (source M y).map (packet p)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (packet_m p).aemeasurable).mpr inferInstance
  have h : ν ⊗ₘ condDistrib id (packet p) (source M y) =
      (source M y).map (fun x => (packet p x,x)) :=
    compProd_map_condDistrib (packet_m p).aemeasurable measurable_id.aemeasurable
  refine Eq.trans (Measure.compProd_congr ?_) h
  exact (conditional_path p M y h).mono fun _ hw => hw.symm

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

def eligible (y : ℕ → S) (w : ℕ → κ) :=
  (∀ j, 0 < sizes p M y w j) ∧ ¬ Summable fun j => sizes p M y w j ^ 2

theorem eligible_meas :
    MeasurableSet {z : (ℕ → κ) × (ℕ → S) | eligible p M z.2 z.1} := by
  have hm (j : ℕ) : Measurable (fun z : (ℕ → κ) × (ℕ → S) => sizes p M z.2 z.1 j) :=
    (measurable_of_countable (fun z : S × κ => cellSize (repack p M z.1) j z.2)).comp
      (show Measurable (fun z : (ℕ → κ) × (ℕ → S) => (z.2 j,z.1 j)) by fun_prop)
  refine MeasurableSet.inter ?_ ?_
  · change MeasurableSet {z : (ℕ → κ) × (ℕ → S) | ∀ j, 0 < sizes p M z.2 z.1 j}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (hm j)
  have hf : Measurable (fun z : (ℕ → κ) × (ℕ → S) => ∑' j, ENNReal.ofReal (sizes p M z.2 z.1 j ^ 2)) := Measurable.tsum (fun j => ((hm j).pow_const 2).ennreal_ofReal)
  have heq : {z : (ℕ → κ) × (ℕ → S) | ¬ Summable fun j => sizes p M z.2 z.1 j ^ 2} =
      {z | ∑' j, ENNReal.ofReal (sizes p M z.2 z.1 j ^ 2) = ∞} := by
    ext z
    change (¬ Summable fun j => sizes p M z.2 z.1 j ^ 2) ↔ ∑' j, ENNReal.ofReal (sizes p M z.2 z.1 j ^ 2) = ∞
    exact ⟨fun h => by
      by_contra he
      apply h
      exact (ENNReal.summable_toReal he).congr fun j => ENNReal.toReal_ofReal (sq_nonneg _),
      fun h hs => hs.tsum_ofReal_ne_top h⟩
  exact (congrArg MeasurableSet heq).mpr (measurableSet_eq_fun hf (show Measurable (fun _ : (ℕ → κ) × (ℕ → S) => (∞:ℝ≥0∞)) from measurable_const))

omit [Countable κ] in
theorem typical_path (y : ℕ → S) (hd : ¬ Summable (costs p M y)) :
    ∀ᵐ x ∂source M y, eligible p M y (packet p x) := by
  exact (ae_all_iff.mpr (fun j => (measurePreserving_eval_infinitePi (fun i => M (y i)) j).quasiMeasurePreserving.ae
    (positive_cells (repack p M (y j)) j))).and (mass_path p M y hd)

theorem spread_path (l : BandLaw m) (L : ∀ i, BandLaw (M i)) (ha : ∀ i, M i ≪ m)
    (w : ℕ → κ) (y : ℕ → S) (h : eligible p M y w) :
    Nonempty (Spread (emissions (byReport p M w) y)) := by
  let K := fun i => 2*(L i).d*(L i).M
  have hk (i : S) : 0 ≤ K i :=
    mul_nonneg (mul_nonneg (by norm_num) ((L i).ha.le.trans (L i).had)) (L i).height
  refine ⟨⟨sizes p M y w,∑ i, K i,l.H,h.1,sum_nonneg (fun i _ => hk i),?_,?_,h.2⟩⟩
  · intro j t δ hδ
    exact (spread_cell (repack p M (y j)) (L (y j)) j w (h.1 j) t δ hδ).trans
      (mul_le_mul_of_nonneg_right (single_le_sum (f:=K) (fun i _ => hk i) (mem_univ (y j))) hδ.le)
  · intro j
    exact ((sizes_ac p M w y j (h.1 j)).trans (ha (y j))).ae_le (l.positive.mono fun _ h' => h'.2)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

variable (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    (J : Kernel (ℕ → κ) (ℕ → S)) [IsMarkovKernel J]


def averaged := (J ⊗ₖ both p M).snd

instance averaged_prob : IsMarkovKernel (averaged p M J) := by unfold averaged;infer_instance

theorem averaged_eq (w : ℕ → κ) : averaged p M J w = stream (byReport p M w) ∘ₘ J w := by
  ext D hd
  unfold averaged
  rw [Kernel.snd_apply' _ _ hd,Kernel.compProd_apply (measurable_snd hd),
    Measure.bind_apply hd (stream (byReport p M w)).aemeasurable]
  rfl

theorem averaged_joint
    (hk : ν ⊗ₘ J = (θ ⊗ₘ source M).map (fun z => (packet p z.2,z.1))) :
    ν ⊗ₘ averaged p M J =
      ((θ ⊗ₘ source M).map Prod.snd).map (fun x => (packet p x,x)) := by
  have hf : Measurable (fun z : (ℕ → S) × Scales => (packet p z.2,z.1)) :=
    ((packet_m p).comp measurable_snd).prodMk measurable_fst
  have hg : Measurable (fun x => (packet p x,x)) := (packet_m p).prodMk measurable_id
  ext E hE
  let F := fun z : (ℕ → κ) × (ℕ → S) => both p M z (Prod.mk z.1 ⁻¹' E)
  have hF : Measurable F := Kernel.measurable_kernel_prodMk_left (κ:=both p M)
    ((((measurable_fst.comp measurable_fst).prodMk measurable_snd)) hE)
  have he : (ν ⊗ₘ averaged p M J) E = ∫⁻ z, F z ∂(ν ⊗ₘ J) := by
    rw [Measure.compProd_apply hE,Measure.lintegral_compProd hF]
    refine lintegral_congr fun w => ?_
    unfold averaged
    rw [Kernel.snd_apply' _ _ (measurable_prodMk_left hE),
      Kernel.compProd_apply (measurable_snd (measurable_prodMk_left hE))]
    rfl
  rw [he,hk,lintegral_map hF hf,Measure.lintegral_compProd (show Measurable (fun a : (ℕ → S) × Scales => F (packet p a.2,a.1)) from hF.comp hf),
    Measure.map_apply hg hE,Measure.map_apply measurable_snd (hg hE),
    Measure.compProd_apply (measurable_snd (hg hE))]
  refine lintegral_congr fun y => ?_
  have ha := congrArg (fun ρ : Measure ((ℕ → κ) × Scales) => ρ E) (fixed_path p M y)
  rw [Measure.compProd_apply hE,lintegral_map _ (packet_m p),Measure.map_apply hg hE] at ha
  · exact ha
  · exact Kernel.measurable_kernel_prodMk_left hE

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

variable (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    (J : Kernel (ℕ → κ) (ℕ → S)) [IsMarkovKernel J]


omit [IsProbabilityMeasure θ] in
theorem inherit_sizes
    (hk : ν ⊗ₘ J = (θ ⊗ₘ source M).map (fun z => (packet p z.2,z.1)))
    (hd : ∀ᵐ y ∂θ, ¬ Summable (costs p M y)) :
    ∀ᵐ w ∂ν, ∀ᵐ y ∂J w, eligible p M y w := by
  suffices h : ∀ᵐ z ∂ν ⊗ₘ J, eligible p M z.2 z.1 from Measure.ae_ae_of_ae_compProd h
  have hf : Measurable (fun z : (ℕ → S) × Scales => (packet p z.2,z.1)) :=
    ((packet_m p).comp measurable_snd).prodMk measurable_fst
  rw [hk,ae_map_iff hf.aemeasurable (eligible_meas p M)]
  apply Measure.ae_compProd_of_ae_ae (hf (eligible_meas p M))
  exact hd.mono fun y hy => typical_path p M y hy

theorem physical_law
    (hk : ν ⊗ₘ J = (θ ⊗ₘ source M).map (fun z => (packet p z.2,z.1)))
    {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (H : Kernel (Scales × ℝ) A) [IsMarkovKernel H]
    {K : Kernel (ℕ → κ) ((Scales × ℝ) × A)} [IsMarkovKernel K]
    (hK : ν ⊗ₘ K = ((((θ ⊗ₘ source M).map Prod.snd).prod μ) ⊗ₘ H).map
      (fun z => (packet p z.1.1,z))) :
    ∀ᵐ w ∂ν, K w = ((stream (byReport p M w) ∘ₘ J w).prod μ) ⊗ₘ H := by
  let Q := (θ ⊗ₘ source M).map Prod.snd
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  let T := (averaged p M J).prod (Kernel.const (ℕ → κ) μ)
  have hT : ν ⊗ₘ T = (Q.prod μ).map (fun z => (packet p z.1,z)) := by
    rw [← Measure.compProd_const]
    exact extend_indep (P:=Q) (packet_m p) (averaged_joint p M θ J hk) (Kernel.const (ℕ → κ) μ)
  have hR : Measurable (fun z : Scales × ℝ => packet p z.1) := (packet_m p).comp measurable_fst
  have he := Kernel.ae_eq_of_compProd_eq (hK.trans (extend_obs hR hT H).symm)
  filter_upwards [he] with w hw
  rw [hw,Kernel.compProd_apply_eq_compProd_sectR]
  unfold T
  rw [Kernel.prod_apply,Kernel.const_apply,averaged_eq]
  rfl

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {Ω D : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace D] [MeasurableEq D]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem push_ae {X : Ω → D} (hx : Measurable X) {p : D → Prop}
    (h : ∀ᵐ ω ∂μ, p (X ω)) : ∀ᵐ w ∂μ.map X, p w := by
  let ν := μ.map X
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  let K := condDistrib id X μ
  have hg : Measurable (fun ω => (X ω,ω)) := hx.prodMk measurable_id
  have he : ν ⊗ₘ K = μ.map (fun ω => (X ω,ω)) :=
    compProd_map_condDistrib hx.aemeasurable measurable_id.aemeasurable
  have hf : MeasurePreserving Prod.snd (ν ⊗ₘ K) μ := by
    refine ⟨measurable_snd,?_⟩
    rw [he,Measure.map_map measurable_snd hg]
    exact Measure.map_id
  have hk : ∀ᵐ z ∂ν ⊗ₘ K, X z.2 = z.1 := by
    rw [he,ae_map_iff hg.aemeasurable (measurableSet_eq_fun (show Measurable (fun z : D × Ω => X z.2) from hx.comp measurable_snd) measurable_fst)]
    exact ae_of_all _ fun _ => rfl
  filter_upwards [Measure.ae_ae_of_ae_compProd (hk.and (hf.quasiMeasurePreserving.ae h))] with w hw
  obtain ⟨u,hu,hh⟩ := hw.exists
  change X u = w at hu
  rw [← hu]
  exact hh

variable {S κ : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Fintype S] [Nonempty S]
    [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]

theorem reported_tail {P : S → S → ℝ} {c : ℝ} (hc : 0 < c)
    (hb : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    {X : Ω → ℕ → κ} {Y : Ω → ℕ → S}
    (hx : Measurable X) (hy : Measurable Y) (hp : transition P μ X Y) (hs : screening μ X Y) :
    ∀ᵐ w ∂μ.map X, trivialTail (condDistrib Y X μ w) :=
  push_ae hx (posterior_markov hc hb hx hy hp hs)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] [Fintype S]

variable (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {A I : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]

def signal (z : (ℕ → S) × Scales) := packet p z.2

def reportsLaw := (θ ⊗ₘ source M).map (signal (S:=S) p)

instance reports_prob : IsProbabilityMeasure (reportsLaw p M θ) :=
  (Measure.isProbabilityMeasure_map_iff ((packet_m p).comp measurable_snd).aemeasurable).mpr inferInstance

def latent := condDistrib Prod.fst (signal (S:=S) p) (θ ⊗ₘ source M)

instance latent_prob : IsMarkovKernel (latent p M θ) := by unfold latent; infer_instance

omit [StandardBorelSpace κ] [Countable κ] in
theorem latent_joint :
    reportsLaw p M θ ⊗ₘ latent p M θ = (θ ⊗ₘ source M).map (fun z => (packet p z.2,z.1)) :=
  compProd_map_condDistrib ((packet_m p).comp measurable_snd).aemeasurable measurable_fst.aemeasurable

def jointOutput := (((θ ⊗ₘ source M).map Prod.snd).prod μ) ⊗ₘ cOut b O hq

instance jointOutput_prob : IsProbabilityMeasure (jointOutput M θ b O hq μ) := by
  have : IsProbabilityMeasure ((θ ⊗ₘ source M).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  unfold jointOutput
  infer_instance

theorem markov_divergent
    (l : BandLaw m) (L : ∀ i, BandLaw (M i)) (ha : ∀ i, M i ≪ m)
    {P : S → S → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (hp : transition P (θ ⊗ₘ source M) (signal p) Prod.fst)
    (hs : screening (θ ⊗ₘ source M) (signal p) Prod.fst)
    (hd : ∀ᵐ y ∂θ, ¬ Summable (costs p M y))
    {K : Kernel (ℕ → κ) (Physical A)} [IsMarkovKernel K]
    (hK : reportsLaw p M θ ⊗ₘ K = (jointOutput M θ b O hq μ).map
      (fun z => (packet p z.1.1,z))) :
    ∀ᵐ w ∂reportsLaw p M θ, trivialTail ((K w).map Prod.snd) := by
  have hx : Measurable (signal (S:=S) p) := (packet_m p).comp measurable_snd
  have hv := reported_tail hc hb hx measurable_fst hp hs
  have hj := latent_joint p M θ
  have he := inherit_sizes p M θ _ hj hd
  have hf := physical_law p M θ _ hj μ (cOut b O hq) hK
  filter_upwards [hv,he,hf] with w hw hw' h
  rw [h]
  have hd' : diffuses (byReport p M w) (latent p M θ w) :=
    hw'.mono (spread_path p M l L ha w)
  have hac : ∀ᵐ y ∂latent p M θ w, ∀ j, emissions (byReport p M w) y j ≪ m :=
    hw'.mono fun y hy j => (sizes_ac p M w y j (hy.1 j)).trans (ha (y j))
  exact fun _ hU => mixed_drift _ _ l b O hq hw hd' hac μ hU

theorem markov_count
    (l : BandLaw m) (L : ∀ i, BandLaw (M i)) (ha : ∀ i, M i ≪ m)
    {P : S → S → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (hp : transition P (θ ⊗ₘ source M) (signal p) Prod.fst)
    (hs : screening (θ ⊗ₘ source M) (signal p) Prod.fst)
    (r : Resets) {C : ℝ} (hC : 0 < C) (hn : countCap p r C)
    (hd : ¬ Summable fun k => exp (-2*r.g (r.s k)))
    {K : Kernel (ℕ → κ) (Physical A)} [IsMarkovKernel K]
    (hK : reportsLaw p M θ ⊗ₘ K = (jointOutput M θ b O hq μ).map
      (fun z => (packet p z.1.1,z))) :
    ∀ᵐ w ∂reportsLaw p M θ, trivialTail ((K w).map Prod.snd) := by
  exact markov_divergent p M θ b O hq μ l L ha hc hb hp hs
    (ae_of_all _ fun y => cap_path p M y ha r hC hn hd) hK

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] [Fintype S]

variable (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {A I : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem admissible (ha : ∀ i, M i ≪ m) :
    ∀ᵐ w ∂reportsLaw p M θ, ∀ᵐ y ∂latent p M θ w, ∀ j,
      emissions (byReport p M w) y j ≪ m := by
  suffices h : ∀ᵐ z ∂reportsLaw p M θ ⊗ₘ latent p M θ, ∀ j, 0 < sizes p M z.2 z.1 j from
    (Measure.ae_ae_of_ae_compProd h).mono fun w hw => hw.mono fun y hy j =>
      (sizes_ac p M w y j (hy j)).trans (ha (y j))
  have hm (j : ℕ) : Measurable (fun z : (ℕ → κ) × (ℕ → S) => sizes p M z.2 z.1 j) :=
    (measurable_of_countable (fun z : S × κ => cellSize (repack p M z.1) j z.2)).comp
      (show Measurable (fun z : (ℕ → κ) × (ℕ → S) => (z.2 j,z.1 j)) by fun_prop)
  have he : MeasurableSet {z : (ℕ → κ) × (ℕ → S) | ∀ j, 0 < sizes p M z.2 z.1 j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (hm j)
  have hf : Measurable (fun z : (ℕ → S) × Scales => (packet p z.2,z.1)) :=
    ((packet_m p).comp measurable_snd).prodMk measurable_fst
  rw [latent_joint,ae_map_iff hf.aemeasurable he]
  apply Measure.ae_compProd_of_ae_ae (hf he)
  refine ae_of_all _ fun y => ae_all_iff.mpr fun j => ?_
  exact (measurePreserving_eval_infinitePi (fun i => M (y i)) j).quasiMeasurePreserving.ae
    (positive_cells (repack p M (y j)) j)

omit [StandardBorelSpace S] [Nonempty S] [Fintype S] [IsProbabilityMeasure m] in
theorem support_paths (l : BandLaw m)
    (R : ℕ → Kernel S ℝ) [∀ j, IsMarkovKernel (R j)]
    (ν : Measure (ℕ → S)) [IsProbabilityMeasure ν]
    (hac : ∀ᵐ y ∂ν, ∀ j, emissions R y j ≪ m) :
    ∀ᵐ x ∂stream R ∘ₘ ν, goodPath l.H x := by
  apply Measure.ae_comp_of_ae_ae
  · unfold goodPath
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
        (measurableSet_le (continuous_abs.measurable.comp (measurable_log.comp (measurable_pi_apply j))) measurable_const)
  filter_upwards [hac] with y hy
  rw [stream_eq]
  exact (ae_all_iff.mpr fun j => (measurePreserving_eval_infinitePi (emissions R y) j).quasiMeasurePreserving.ae
    ((hy j).ae_le l.positive)).mono fun _ h j _ => h j

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] [Fintype S]

variable (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {A I : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem markov_upper
    (l : BandLaw m) (ha : ∀ i, M i ≪ m)
    {P : S → S → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (hp : transition P (θ ⊗ₘ source M) (signal p) Prod.fst)
    (hs : screening (θ ⊗ₘ source M) (signal p) Prod.fst)
    {K : Kernel (ℕ → κ) (Physical A)} [IsMarkovKernel K]
    (hK : reportsLaw p M θ ⊗ₘ K = (jointOutput M θ b O hq μ).map
      (fun z => (packet p z.1.1,z))) :
    ∀ᵐ w ∂reportsLaw p M θ, ∀ (d : ℕ → ℝ) (L : Scales → ℝ), Measurable L →
      (∀ᵐ z ∂K w, centered d L z.1.1) →
      (K w).map (fun z => z.1.2+L z.1.1) ≪ volume ∧
      ∀ U : Set (Letters A), InCompletedTail ((K w).map Prod.snd) U →
        ∃ E : Set ℝ, MeasurableSet E ∧
          {z : Physical A | z.1.2+L z.1.1 ∈ E} =ᵐ[K w] Prod.snd ⁻¹' U := by
  have hx : Measurable (signal (S:=S) p) := (packet_m p).comp measurable_snd
  have hv := reported_tail hc hb hx measurable_fst hp hs
  have hf := physical_law p M θ _ (latent_joint p M θ) μ (cOut b O hq) hK
  filter_upwards [hv,admissible p M θ ha,hf] with w hw hac h
  rw [h]
  intro d L hL hz
  let Q := stream (byReport p M w) ∘ₘ latent p M θ w
  let H := cOut b O hq
  have ht : ∀ᵐ x ∂Q, centered d L x := by
    have h' : ∀ᵐ z ∂Q.prod μ, centered d L z.1 :=
      (Measure.ae_ae_of_ae_compProd hz).mono fun _ hh => hh.exists.choose_spec
    exact (Measure.ae_ae_of_ae_prod h').mono fun _ hh => hh.exists.choose_spec
  have ha' := hac.mono fun _ h' => h' 1
  refine ⟨?_,fun _ hU => mixture_upper _ _ l b O hq hw hL ht ha' (support_paths l _ _ hac) μ hU⟩
  have hF : (Q.prod μ ⊗ₘ H).map Prod.fst = Q.prod μ := Measure.fst_compProd _ _
  have hZ : Measurable (fun z : Scales × ℝ => z.2+L z.1) := measurable_snd.add (hL.comp measurable_fst)
  have hu := congrArg (fun ρ : Measure (Scales × ℝ) => ρ.map (fun z => z.2+L z.1)) hF
  rw [Measure.map_map hZ measurable_fst] at hu
  exact (show ((Q.prod μ ⊗ₘ H).map ((fun z : Scales × ℝ => z.2 + L z.1) ∘ Prod.fst)) ≪ volume from by
    rw [hu]
    exact mixture_density _ _ l hL ht ha' μ)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] [Fintype S]

variable (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {A I : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]

variable [Nonempty A]

def givenReports := condDistrib id (fun z : Physical A => packet p z.1.1) (jointOutput M θ b O hq μ)

instance given_prob : IsMarkovKernel (givenReports p M θ b O hq μ) := by
  unfold givenReports
  infer_instance

omit [StandardBorelSpace κ] [Countable κ] [Nonempty S] [Nonempty A] in
theorem output_scales : MeasurePreserving (fun z : Physical A => z.1.1) (jointOutput M θ b O hq μ)
    ((θ ⊗ₘ source M).map Prod.snd) := by
  let Q := (θ ⊗ₘ source M).map Prod.snd
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hf : MeasurePreserving Prod.fst (jointOutput M θ b O hq μ) (Q.prod μ) :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  exact measurePreserving_fst.comp hf

omit [StandardBorelSpace κ] [Countable κ] [Nonempty S] in
theorem given_joint : reportsLaw p M θ ⊗ₘ givenReports p M θ b O hq μ =
    (jointOutput M θ b O hq μ).map (fun z => (packet p z.1.1,z)) := by
  have h := output_scales M θ b O hq μ
  have hx : Measurable (fun z : Physical A => packet p z.1.1) := (packet_m p).comp h.measurable
  have he : (jointOutput M θ b O hq μ).map (fun z => packet p z.1.1) = reportsLaw p M θ := by
    have hf := congrArg (fun ρ : Measure Scales => ρ.map (packet p)) h.map_eq
    rw [Measure.map_map (packet_m p) h.measurable,Measure.map_map (packet_m p) measurable_snd] at hf
    exact hf
  rw [← he]
  exact compProd_map_condDistrib hx.aemeasurable measurable_id.aemeasurable

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem weigh {A B : Set Ω} {f : Ω → ℝ} (hf : Measurable f) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ U, MeasurableSet U → μ.real (f ⁻¹' U ∩ A) = μ.real (f ⁻¹' U ∩ B)*a) :
    (∫ x in A, f x ∂μ) = (∫ x in B, f x ∂μ)*a := by
  have he : (μ.restrict A).map f = ENNReal.ofReal a • (μ.restrict B).map f := by
    ext U hU
    rw [Measure.map_apply hf hU,Measure.smul_apply,Measure.map_apply hf hU,
      Measure.restrict_apply (hf hU),Measure.restrict_apply (hf hU),smul_eq_mul]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,mul_comm]
    exact h U hU
  have hh (S : Set Ω) : (∫ x, x ∂(μ.restrict S).map f) = ∫ x in S, f x ∂μ :=
    integral_map hf.aemeasurable measurable_id.aestronglyMeasurable
  rw [← hh,he,integral_smul_measure,ENNReal.toReal_ofReal ha,smul_eq_mul,hh,mul_comm]

theorem weigh_pair {J : Set Ω} {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ U V, MeasurableSet U → MeasurableSet V →
      μ.real ((f ⁻¹' U ∩ g ⁻¹' V) ∩ J) =
        μ.real (f ⁻¹' U ∩ J) * (μ.real (g ⁻¹' V ∩ J) / μ.real J)) :
    (∫ x in J, f x*g x ∂μ) =
      (∫ x in J, f x ∂μ) * ((∫ x in J, g x ∂μ) / μ.real J) := by
  by_cases hz : μ J = 0
  · simp [Measure.restrict_eq_zero.mpr hz]
  let ν := (μ J)⁻¹ • μ.restrict J
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hz
  have hi : IndepFun f g ν := by
    refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun U V hU hV => ?_
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
    have e (D : Set Ω) (hd : MeasurableSet D) : (ν D).toReal = (μ.real J)⁻¹*μ.real (D ∩ J) := by
      unfold ν
      rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hd,ENNReal.toReal_mul,ENNReal.toReal_inv]
      rfl
    rw [ENNReal.toReal_mul,e _ ((hf hU).inter (hg hV)),e _ (hf hU),e _ (hg hV),h U V hU hV]
    ring
  have ht := hi.integral_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable
  unfold ν at ht
  simp only [integral_smul_measure, ENNReal.toReal_inv,smul_eq_mul,Pi.mul_apply] at ht
  have hn : μ.real J ≠ 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).not.mpr hz
  apply mul_left_cancel₀ (inv_ne_zero hn)
  change (μ.real J)⁻¹ * ∫ x in J, f x*g x ∂μ = _ at ht
  rw [ht]
  unfold Measure.real
  ring

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer

def localEvent (J : Set ℕ) (E : Set Scales) :=
  MeasurableSet E ∧ ∀ x y : Scales, (∀ i ∈ J, x i = y i) → (x ∈ E ↔ y ∈ E)

abbrev part (J : Set ℕ) : MeasurableSpace Scales :=
  ⨆ i ∈ J, MeasurableSpace.comap (fun x : Scales => x i) inferInstance

theorem local_meas {J : Set ℕ} {E : Set Scales} (h : localEvent J E) :
    MeasurableSet[part J] E := by
  let f := fun (x : Scales) (i : ℕ) => if i ∈ J then x i else 0
  have hm : Measurable[part J] f := by
    refine (@measurable_pi_iff _ _ _ (part J) _ _).2 fun i => ?_
    by_cases hi : i ∈ J
    · simp only [f,ite_eq_left hi]
      exact measurable_iff_comap_le.mpr (le_iSup₂_of_le i hi le_rfl)
    simp only [f,ite_eq_right hi]
    exact measurable_const
  have he : E = f ⁻¹' E := Set.ext fun x => h.2 x (f x) fun i hi => by simp [f,hi]
  rw [he]
  exact hm h.1

variable (p q : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (p j)] [∀ j, IsProbabilityMeasure (q j)]

theorem local_same {J : Set ℕ} {E : Set Scales} (h : localEvent J E) (hp : ∀ i ∈ J, p i = q i) :
    (Measure.infinitePi p).real E = (Measure.infinitePi q).real E := by
  let f := fun (x : Scales) (i : J) => x i
  let g := fun (u : J → ℝ) (i : ℕ) => if hi : i ∈ J then u ⟨i,hi⟩ else 0
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ J
    · simp only [g,dite_eq_left hi]
      exact measurable_pi_apply _
    simp only [g,dite_eq_right hi]
    exact measurable_const
  have he : f ⁻¹' (g ⁻¹' E) = E := Set.ext fun x => h.2 (g (f x)) x fun i hi => by simp [g,f,hi]
  have hs : (fun i : J => p i.val) = (fun i : J => q i.val) := funext fun i => hp _ i.property
  have ht : (Measure.infinitePi p).map f = (Measure.infinitePi q).map f :=
    (Measure.map_infinitePi_infinitePi_of_inj (P:=p) (Subtype.val_injective (p:=fun i => i ∈ J))).trans
      ((congrArg (fun u : J → Measure ℝ => Measure.infinitePi u) hs).trans
        (Measure.map_infinitePi_infinitePi_of_inj (P:=q) Subtype.val_injective).symm)
  have hu := congrArg (fun μ : Measure (J → ℝ) => μ (g ⁻¹' E)) ht
  rw [Measure.map_apply hf (hg h.1), Measure.map_apply hf (hg h.1), he] at hu
  exact congrArg ENNReal.toReal hu

theorem local_product {J L : Set ℕ} {E D : Set Scales} (hd : Disjoint J L)
    (he : localEvent J E) (hf : localEvent L D) :
    (Measure.infinitePi p).real (E ∩ D) =
      (Measure.infinitePi p).real E * (Measure.infinitePi p).real D := by
  let m (i : ℕ) := MeasurableSpace.comap (fun x : Scales => x i) inferInstance
  have hi : iIndep m (Measure.infinitePi p) :=
    iIndepFun_infinitePi (P:=p) (X:=fun _ a => a) (fun _ => measurable_id)
  have h : Indep (part J) (part L) (Measure.infinitePi p) :=
    indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi hd
  have hu := (Indep_iff _ _ _).mp h E D (local_meas he) (local_meas hf)
  rw [measureReal_def,hu,ENNReal.toReal_mul]
  rfl

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

variable (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]


def slice (E : Set ((ℕ → S) × Scales)) (y : ℕ → S) := (source M y).real (Prod.mk y ⁻¹' E)

theorem slice_m {E : Set ((ℕ → S) × Scales)} (he : MeasurableSet E) :
    Measurable (slice M E) :=
  (Kernel.measurable_kernel_prodMk_left (κ:=source M) he).ennreal_toReal

omit [MeasurableSpace κ] [MeasurableSingletonClass S] [Fintype S] in
theorem local_section {J : Set ℕ} {E : Set ((ℕ → S) × Scales)}
    (he : depends (signal p) Prod.fst J E) (y : ℕ → S) : localEvent J (Prod.mk y ⁻¹' E) := by
  refine ⟨measurable_prodMk_left he.1,fun x x' h => he.2 _ _ fun i hi => ?_⟩
  exact ⟨congrArg (p i).g (h i hi),rfl⟩

omit [MeasurableSpace κ] in
theorem slice_depends {J : Set ℕ} {E : Set ((ℕ → S) × Scales)}
    (he : depends (signal p) Prod.fst J E) {U : Set ℝ} (hu : MeasurableSet U) :
    depends id id J (slice M E ⁻¹' U) := by
  refine ⟨slice_m M he.1 hu,fun y y' h => ?_⟩
  have hh : Prod.mk y ⁻¹' E = Prod.mk y' ⁻¹' E :=
    Set.ext fun x => he.2 (y,x) (y',x) fun i hi => ⟨rfl,(h i hi).2⟩
  have ht : slice M E y = slice M E y' := by
    unfold slice
    rw [hh]
    exact local_same (fun i => M (y i)) (fun i => M (y' i))
      (local_section p he y') fun i hi => congrArg M (h i hi).2
  exact iff_of_eq (congrArg (fun t => t ∈ U) ht)

theorem slice_mass {E : Set ((ℕ → S) × Scales)} (he : MeasurableSet E) :
    (θ ⊗ₘ source M).real E = ∫ y, slice M E y ∂θ := by
  rw [← integral_indicator_one he,Measure.integral_compProd (show Integrable (E.indicator (1 : ((ℕ → S) × Scales) → ℝ)) (θ ⊗ₘ source M) from (integrable_const (1:ℝ)).indicator he)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact integral_indicator_one (measurable_prodMk_left he)

theorem slice_on {E : Set ((ℕ → S) × Scales)} (he : MeasurableSet E)
    {B : Set (ℕ → S)} (hb : MeasurableSet B) :
    (θ ⊗ₘ source M).real (E ∩ Prod.fst ⁻¹' B) = ∫ y in B, slice M E y ∂θ := by
  rw [slice_mass M θ (he.inter (measurable_fst hb)),← integral_indicator hb]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy]
    unfold slice
    congr 1
    ext x
    simp [hy]
  rw [Set.indicator_of_notMem hy]
  have hx : Prod.mk y ⁻¹' (E ∩ Prod.fst ⁻¹' B) = ∅ := by ext; simp [hy]
  simp [slice,hx]

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

variable (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]



variable {P : S → S → ℝ}

theorem lift_transition (hP : ∀ i j, 0 ≤ P i j) (h : transition P θ id id) :
    transition P (θ ⊗ₘ source M) (signal p) Prod.fst := by
  intro n hn E he i j
  let A := {y : ℕ → S | y (n-1) = i}
  let B := {y : ℕ → S | y n = j}
  have hA : MeasurableSet A := (measurable_pi_apply _) (measurableSet_singleton _)
  have hB : MeasurableSet B := (measurable_pi_apply _) (measurableSet_singleton _)
  change (θ ⊗ₘ source M).real ((E ∩ Prod.fst ⁻¹' A) ∩ Prod.fst ⁻¹' B) =
    (θ ⊗ₘ source M).real (E ∩ Prod.fst ⁻¹' A) * P i j
  rw [Set.inter_assoc,← Set.preimage_inter,slice_on M θ he.1 (hA.inter hB),slice_on M θ he.1 hA]
  refine weigh θ (slice_m M he.1) (hP i j) fun U hU => ?_
  rw [← Set.inter_assoc]
  exact h n hn _ (slice_depends p M he hU) i j

theorem lift_screening (h : screening θ id id) :
    screening (θ ⊗ₘ source M) (signal p) Prod.fst := by
  intro n hn E D he hd j
  let B := {y : ℕ → S | y n = j}
  have hB : MeasurableSet B := (measurable_pi_apply _) (measurableSet_singleton _)
  have hq : (θ ⊗ₘ source M).real (Prod.fst ⁻¹' B) = θ.real B := by
    have hf : MeasurePreserving Prod.fst (θ ⊗ₘ source M) θ :=
      ⟨measurable_fst,Measure.fst_compProd _ _⟩
    exact congrArg ENNReal.toReal (hf.measure_preimage hB.nullMeasurableSet)
  change (θ ⊗ₘ source M).real ((E ∩ D) ∩ Prod.fst ⁻¹' B) =
    (θ ⊗ₘ source M).real (E ∩ Prod.fst ⁻¹' B) *
    ((θ ⊗ₘ source M).real (D ∩ Prod.fst ⁻¹' B) / (θ ⊗ₘ source M).real (Prod.fst ⁻¹' B))
  rw [hq,slice_on M θ (he.1.inter hd.1) hB,slice_on M θ he.1 hB,slice_on M θ hd.1 hB]
  have heq : slice M (E ∩ D) = fun y => slice M E y * slice M D y := by
    ext y
    exact local_product (fun i => M (y i))
      (Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr (show n ≤ _ from h₂)) h₁)
      (local_section p he y) (local_section p hd y)
  rw [heq]
  exact weigh_pair θ (slice_m M he.1) (slice_m M hd.1) fun U V hU hV =>
    h n hn _ _ (slice_depends p M he hU) (slice_depends p M hd hV) j

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open SequenceLaw FilterChain RowModel Rows Recovery Observer
open scoped Topology
variable {S κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]

variable [MeasurableSpace κ] [StandardBorelSpace κ] [Countable κ]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] [Fintype S]

variable (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {A I : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]

variable [Nonempty A]

theorem state_divergent
    (l : BandLaw m) (L : ∀ i, BandLaw (M i)) (ha : ∀ i, M i ≪ m)
    {P : S → S → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (hp : transition P θ id id)
    (hs : screening θ id id)
    (hd : ∀ᵐ y ∂θ, ¬ Summable (costs p M y)) :
    ∀ᵐ w ∂reportsLaw p M θ, trivialTail ((givenReports p M θ b O hq μ w).map Prod.snd) := by
  exact markov_divergent p M θ b O hq μ l L ha hc hb
    (lift_transition p M θ (fun i j => hc.le.trans (hb i j).1) hp)
    (lift_screening p M θ hs) hd (given_joint p M θ b O hq μ)

theorem state_count
    (l : BandLaw m) (L : ∀ i, BandLaw (M i)) (ha : ∀ i, M i ≪ m)
    {P : S → S → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (hp : transition P θ id id)
    (hs : screening θ id id)
    (r : Resets) {C : ℝ} (hC : 0 < C) (hn : countCap p r C)
    (hd : ¬ Summable fun k => exp (-2*r.g (r.s k))) :
    ∀ᵐ w ∂reportsLaw p M θ, trivialTail ((givenReports p M θ b O hq μ w).map Prod.snd) := by
  exact markov_count p M θ b O hq μ l L ha hc hb
    (lift_transition p M θ (fun i j => hc.le.trans (hb i j).1) hp)
    (lift_screening p M θ hs) r hC hn hd (given_joint p M θ b O hq μ)

theorem state_upper
    (l : BandLaw m) (ha : ∀ i, M i ≪ m)
    {P : S → S → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (hp : transition P θ id id)
    (hs : screening θ id id) :
    ∀ᵐ w ∂reportsLaw p M θ, ∀ (d : ℕ → ℝ) (L : Scales → ℝ), Measurable L →
      (∀ᵐ z ∂givenReports p M θ b O hq μ w, centered d L z.1.1) →
      (givenReports p M θ b O hq μ w).map (fun z => z.1.2+L z.1.1) ≪ volume ∧
      ∀ U : Set (Letters A), InCompletedTail ((givenReports p M θ b O hq μ w).map Prod.snd) U →
        ∃ E : Set ℝ, MeasurableSet E ∧
          {z : Physical A | z.1.2+L z.1.1 ∈ E} =ᵐ[givenReports p M θ b O hq μ w] Prod.snd ⁻¹' U := by
  exact markov_upper p M θ b O hq μ l ha hc hb
    (lift_transition p M θ (fun i j => hc.le.trans (hb i j).1) hp)
    (lift_screening p M θ hs) (given_joint p M θ b O hq μ)

end Irregular.Posterior
end
end
#print axioms Irregular.Posterior.emissions_m
#print axioms Irregular.Posterior.stream_eq
#print axioms Irregular.Posterior.stream_cut
#print axioms Irregular.Posterior.certain_of_trivial
#print axioms Irregular.Posterior.stream_trivial
#print axioms Irregular.Posterior.mean_mixture
#print axioms Irregular.Posterior.mixed_constant
#print axioms Irregular.Posterior.mixed_drift
#print axioms Irregular.Posterior.resample_center
#print axioms Irregular.Posterior.transfer
#print axioms Irregular.Posterior.mixture_section
#print axioms Irregular.Posterior.mixture_avoid
#print axioms Irregular.Posterior.mixture_density
#print axioms Irregular.Posterior.mixture_stable
#print axioms Irregular.Posterior.mixture_upper
#print axioms Irregular.Posterior.mass_path
#print axioms Irregular.Posterior.cap_path
#print axioms Irregular.Posterior.both_eq
#print axioms Irregular.Posterior.both_cells
#print axioms Irregular.Posterior.sizes_ac
#print axioms Irregular.Posterior.refresh_path
#print axioms Irregular.Posterior.conditional_path
#print axioms Irregular.Posterior.fixed_path
#print axioms Irregular.Posterior.eligible_meas
#print axioms Irregular.Posterior.typical_path
#print axioms Irregular.Posterior.spread_path
#print axioms Irregular.Posterior.averaged_eq
#print axioms Irregular.Posterior.averaged_joint
#print axioms Irregular.Posterior.inherit_sizes
#print axioms Irregular.Posterior.physical_law
#print axioms Irregular.Posterior.push_ae
#print axioms Irregular.Posterior.reported_tail
#print axioms Irregular.Posterior.latent_joint
#print axioms Irregular.Posterior.markov_divergent
#print axioms Irregular.Posterior.markov_count
#print axioms Irregular.Posterior.admissible
#print axioms Irregular.Posterior.support_paths
#print axioms Irregular.Posterior.markov_upper
#print axioms Irregular.Posterior.output_scales
#print axioms Irregular.Posterior.given_joint
#print axioms Irregular.Posterior.weigh
#print axioms Irregular.Posterior.weigh_pair
#print axioms Irregular.Posterior.local_meas
#print axioms Irregular.Posterior.local_same
#print axioms Irregular.Posterior.local_product
#print axioms Irregular.Posterior.slice_m
#print axioms Irregular.Posterior.local_section
#print axioms Irregular.Posterior.slice_depends
#print axioms Irregular.Posterior.slice_mass
#print axioms Irregular.Posterior.slice_on
#print axioms Irregular.Posterior.lift_transition
#print axioms Irregular.Posterior.lift_screening
#print axioms Irregular.Posterior.state_divergent
#print axioms Irregular.Posterior.state_count
#print axioms Irregular.Posterior.state_upper
