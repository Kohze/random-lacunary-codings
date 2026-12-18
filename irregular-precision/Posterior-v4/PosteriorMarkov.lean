import TailLaw
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Kernel.CondDistrib
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {A : Type*} [MeasurableSpace A]

theorem extend_bound (P Q : Measure (ℕ → A)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {a : ℝ≥0∞} (ha : a ≠ ∞)
    (h : ∀ E ∈ measurableCylinders (fun _ : ℕ => A), a * P E ≤ Q E)
    (D : Set (ℕ → A)) (hd : MeasurableSet D) : a * P D ≤ Q D := by
  have hfin : IsFiniteMeasure (a • P) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ha.lt_top (measure_lt_top _ _)
  have he := cylinder_variation (a • P) Q 0 fun E hE => by
    rw [Measure.smul_apply,smul_eq_mul,add_zero]
    exact h E hE
  have hf : (a • P) D - Q D ≤ 0 := (le_iSup₂_of_le D hd le_rfl).trans he
  rw [Measure.smul_apply,smul_eq_mul,tsub_le_iff_right,zero_add] at hf
  exact hf

def joins (P : Measure (ℕ → A)) (c : ℝ≥0∞) :=
  ∀ E ∈ measurableCylinders (fun _ : ℕ => A), ∃ n : ℕ,
    ∀ D ∈ measurableCylinders (fun _ : ℕ => A),
      c * P E * P (dropLetters n ⁻¹' D) ≤ P (E ∩ dropLetters n ⁻¹' D)

theorem arbitrary_future (P : Measure (ℕ → A)) [IsProbabilityMeasure P]
    {c : ℝ≥0∞} (hf : c ≠ ∞) (hj : joins P c)
    {E : Set (ℕ → A)} (he : E ∈ measurableCylinders (fun _ : ℕ => A)) :
    ∃ n : ℕ, ∀ D : Set (ℕ → A), MeasurableSet D →
      c * P E * P (dropLetters n ⁻¹' D) ≤ P (E ∩ dropLetters n ⁻¹' D) := by
  obtain ⟨n,hn⟩ := hj E he
  have hm : Measurable (dropLetters (A:=A) n) :=
    Measurable.of_eval (fun i => measurable_pi_apply (n+i))
  have h : ∀ D ∈ measurableCylinders (fun _ : ℕ => A),
      (c * P E) * (P.map (dropLetters n)) D ≤ ((P.restrict E).map (dropLetters n)) D := by
    intro D hd
    have hd' := MeasurableSet.of_mem_measurableCylinders hd
    rw [Measure.map_apply hm hd',Measure.map_apply hm hd',Measure.restrict_apply
      (hd'.preimage hm),Set.inter_comm]
    exact hn D hd
  refine ⟨n,fun D hd => ?_⟩
  have hu := extend_bound _ _ (ENNReal.mul_ne_top hf (measure_ne_top _ _)) h D hd
  rw [Measure.map_apply hm hd,Measure.map_apply hm hd,Measure.restrict_apply
    (hd.preimage hm),Set.inter_comm] at hu
  exact hu

theorem tail_zero_one (P : Measure (ℕ → A)) [IsProbabilityMeasure P]
    {c : ℝ≥0∞} (hc : c ≠ 0) (hf : c ≠ ∞) (hj : joins P c)
    {E : Set (ℕ → A)} (ht : InCompletedTail P E) :
    P E = 0 ∨ P Eᶜ = 0 := by
  obtain ⟨D,hd,he⟩ := ht 0
  have hm : Measurable (dropLetters (A:=A) 0) :=
    Measurable.of_eval (fun i => measurable_pi_apply (0+i))
  let U := dropLetters (A:=A) 0 ⁻¹' D
  have hu : MeasurableSet U := hd.preimage hm
  have h : ∀ T ∈ measurableCylinders (fun _ : ℕ => A), c * P U * P T ≤ P.restrict U T := by
    intro T hT
    obtain ⟨n,hn⟩ := arbitrary_future P hf hj hT
    obtain ⟨B,hB,hb⟩ := ht n
    have he' : U =ᵐ[P] dropLetters n ⁻¹' B := he.symm.trans hb
    have hh : T ∩ U =ᵐ[P] T ∩ dropLetters n ⁻¹' B := he'.mono fun _ h' => congrArg (_ ∧ ·) h'
    rw [Measure.restrict_apply (MeasurableSet.of_mem_measurableCylinders hT),measure_congr hh,
      measure_congr he',mul_right_comm]
    exact hn _ hB
  have hh := extend_bound _ _ (ENNReal.mul_ne_top hf (measure_ne_top _ _)) h _ hu.compl
  rw [Measure.restrict_apply hu.compl,Set.compl_inter_self,measure_empty,nonpos_iff_eq_zero,
    mul_eq_zero,mul_eq_zero] at hh
  rw [measure_congr he,measure_congr (show Eᶜ =ᵐ[P] Uᶜ from he.mono fun _ he' => congrArg Not he')]
  exact hh.imp_left fun h' => h'.resolve_left hc

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open scoped Topology

variable {S : Type*} [Fintype S]

def pairMass (P : S → S → ℝ) (a b : S → ℝ) :=
  ∑ i, ∑ j, a i*P i j*b j

theorem pair_bounds (P : S → S → ℝ) {c : ℝ}
    (hp : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (a b : S → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    c*((∑ i, a i)*(∑ j, b j)) ≤ pairMass P a b ∧
      pairMass P a b ≤ (∑ i, a i)*(∑ j, b j) := by
  unfold pairMass
  rw [sum_mul]
  simp only [mul_sum]
  constructor
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    calc
      _ = a i*c*b j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hp i j).1 (ha i)) (hb j)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (ha i) (hp i j).2) (hb j)

theorem pair_minorize (P : S → S → ℝ) {c : ℝ} (hc : 0 < c)
    (hp : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    {a b d e : S → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ j, 0 ≤ e j) :
    c^2 * pairMass P a e * pairMass P d b ≤ pairMass P a b * pairMass P d e := by
  have h1 := pair_bounds P hp a b ha hb
  have h2 := pair_bounds P hp d e hd he
  have h3 := pair_bounds P hp a e ha he
  have h4 := pair_bounds P hp d b hd hb
  have hpos (f : S → ℝ) (h : ∀ i, 0 ≤ f i) : 0 ≤ ∑ i, f i := sum_nonneg fun i _ => h _
  have hA := hpos a ha
  have hB := hpos b hb
  have hD := hpos d hd
  have hE := hpos e he
  calc
    _ ≤ c^2 * ((∑ i,a i)*(∑ i,e i))*((∑ i,d i)*(∑ i,b i)) := by
      have : 0 ≤ pairMass P d b := le_trans (by positivity) h4.1
      exact mul_le_mul (mul_le_mul_of_nonneg_left h3.2 (sq_nonneg _)) h4.2 this (by positivity)
    _ = (c*((∑ i,a i)*(∑ i,b i)))*(c*((∑ i,d i)*(∑ i,e i))) := by ring
    _ ≤ _ := mul_le_mul h1.1 h2.1 (by positivity) (le_trans (by positivity) h1.1)

variable {A : Type*} [MeasurableSpace A]

def cut (P : S → S → ℝ) (μ : Measure (ℕ → A)) (E F : Set (ℕ → A)) :=
  ∃ a b d e : S → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧
    (∀ i, 0 ≤ d i) ∧ (∀ j, 0 ≤ e j) ∧
    μ.real (E ∩ F) = pairMass P a b ∧ μ.real E = pairMass P a e ∧
    μ.real F = pairMass P d b ∧ 1 = pairMass P d e

theorem cut_bound {P : S → S → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    {μ : Measure (ℕ → A)} {E F : Set (ℕ → A)} (h : cut P μ E F) :
    c^2 * μ.real E * μ.real F ≤ μ.real (E ∩ F) := by
  obtain ⟨a,b,d,e,ha,hb,hd,he,h₁,h₂,h₃,h₄⟩ := h
  have ht := pair_minorize P hc hp ha hb hd he
  rw [← h₁,← h₂,← h₃,← h₄,mul_one] at ht
  exact ht
end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open scoped Topology
variable {A S : Type*} [MeasurableSpace A] [Fintype S]

def past (E : Set (ℕ → A)) (n : ℕ) :=
  ∀ x y : ℕ → A, (∀ i, i < n → x i = y i) → (x ∈ E ↔ y ∈ E)

theorem past_some {E : Set (ℕ → A)}
    (he : E ∈ measurableCylinders (fun _ : ℕ => A)) :
    ∃ n : ℕ, 0 < n ∧ past E n := by
  obtain ⟨J,U,_,heq⟩ := (mem_measurableCylinders E).mp he
  refine ⟨J.sup id + 1,Nat.succ_pos _,fun x y h => ?_⟩
  have hh : J.restrict x = J.restrict y :=
    funext fun j => h _ (Nat.lt_succ_of_le (le_sup (f:=id) j.property))
  rw [heq,mem_cylinder,mem_cylinder,hh]

def finiteCuts (P : S → S → ℝ) (μ : Measure (ℕ → A)) :=
  ∀ n, 0 < n → ∀ E ∈ measurableCylinders (fun _ : ℕ => A), past E n →
    ∀ D ∈ measurableCylinders (fun _ : ℕ => A), cut P μ E (dropLetters n ⁻¹' D)

theorem limits_join {P : S → S → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ]
    (R : ℕ → Measure (ℕ → A)) (hR : ∀ l, finiteCuts P (R l))
    (he : ∀ E ∈ measurableCylinders (fun _ : ℕ => A),
      Tendsto (fun l => (R l).real E) atTop (𝓝 (μ.real E)))
    (ht : ∀ n, ∀ D ∈ measurableCylinders (fun _ : ℕ => A),
      ∀ E ∈ measurableCylinders (fun _ : ℕ => A),
      Tendsto (fun l => (R l).real (E ∩ dropLetters n ⁻¹' D)) atTop
        (𝓝 (μ.real (E ∩ dropLetters n ⁻¹' D)))) :
    joins μ (ENNReal.ofReal (c^2)) := by
  intro E hE
  obtain ⟨n,hn,ha⟩ := past_some hE
  refine ⟨n,fun D hD => ?_⟩
  let F := dropLetters (A:=A) n ⁻¹' D
  have hf : Tendsto (fun l => (R l).real F) atTop (𝓝 (μ.real F)) := by
    simpa only [Set.univ_inter] using ht n D hD _ (univ_mem_measurableCylinders _)
  have hl : c^2 * μ.real E * μ.real F ≤ μ.real (E ∩ F) :=
    le_of_tendsto_of_tendsto' (((he _ hE).const_mul _).mul hf) (ht n D hD E hE)
      fun l => cut_bound hc hp (hR l n hn E hE ha D hD)
  have hu := ENNReal.ofReal_le_ofReal hl
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)] at hu
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hu

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open scoped Topology
variable {Ω A B : Type*} [mΩ : MeasurableSpace Ω] [mB : MeasurableSpace B]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ → B} {Y : Ω → A}

def takeReports (X : Ω → ℕ → B) (n : ℕ) (ω : Ω) (i : Set.Iic n) := X ω i.val

theorem take_m (hx : Measurable X) (n : ℕ) : Measurable (takeReports X n) :=
  Measurable.of_eval fun i => (measurable_pi_apply i.val).comp hx

def reports (hx : Measurable X) : Filtration ℕ mΩ where
  seq n := MeasurableSpace.comap (takeReports X n) inferInstance
  mono' n k h := by
    rintro E ⟨D,hD,rfl⟩
    let f := fun (x : Set.Iic k → B) (i : Set.Iic n) =>
      x ⟨i.val,Set.mem_Iic.mpr ((Set.mem_Iic.mp i.property).trans h)⟩
    have hm : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
    exact ⟨f ⁻¹' D,hD.preimage hm,rfl⟩
  le' n := (take_m hx n).comap_le

theorem all_reports (hx : Measurable X) :
    (⨆ n, reports hx n) = MeasurableSpace.comap X inferInstance := by
  have he : MeasurableSpace.comap X inferInstance =
      ⨆ i, MeasurableSpace.comap (fun ω => X ω i) mB :=
    MeasurableSpace.comap_process_pi (fun i ω => X ω i)
  rw [he]
  have hr (n : ℕ) : reports hx n =
      ⨆ i : Set.Iic n, MeasurableSpace.comap (fun ω => X ω i.val) mB :=
    MeasurableSpace.comap_process_pi (fun (i : Set.Iic n) ω => X ω i.val)
  simp_rw [hr]
  exact le_antisymm (iSup_le fun _ => iSup_le fun i => le_iSup_of_le i.val le_rfl)
    (iSup_le fun i => le_iSup_of_le i (le_iSup_of_le (⟨i,Set.mem_Iic.mpr le_rfl⟩ : Set.Iic i) le_rfl))

theorem converge_reports (hx : Measurable X) (hy : Measurable Y)
    {E : Set A} (he : MeasurableSet E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (condDistrib Y (takeReports X n) μ (takeReports X n ω)).real E)
      atTop (𝓝 ((condDistrib Y X μ (X ω)).real E)) := by
  have h := tendsto_ae_condExp (ℱ := reports hx) (μ:=μ) ((Y ⁻¹' E).indicator (fun _ => (1:ℝ)))
  rw [all_reports hx] at h
  filter_upwards [h,condDistrib_ae_eq_condExp (μ:=μ) hx hy he,
    ae_all_iff.mpr fun n => condDistrib_ae_eq_condExp (μ:=μ) (take_m hx n) hy he]
    with ω hw ht hs
  rw [ht]
  exact hw.congr' (Eventually.of_forall fun n => (hs n).symm)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

open scoped Topology
variable {Ω A B S : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace A] [Fintype A] [StandardBorelSpace A] [Nonempty A]
    [Fintype S] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ → B} {Y : Ω → ℕ → A}

omit [StandardBorelSpace A] [Nonempty A] in
theorem count_cyl : (measurableCylinders (fun _ : ℕ => A)).Countable := by
  let f := fun v : Σ J : Finset ℕ, Set (J → A) => cylinder (α:=fun _ : ℕ => A) v.1 v.2
  apply (Set.countable_range f).mono
  intro E hE
  obtain ⟨J,D,_,h⟩ := (mem_measurableCylinders E).mp hE
  exact ⟨⟨J,D⟩,h.symm⟩

theorem posterior_trivial {P : S → S → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (hx : Measurable X) (hy : Measurable Y)
    (hcyl : ∀ n, ∀ᵐ ω ∂μ, finiteCuts P (condDistrib Y (takeReports X n) μ (takeReports X n ω))) :
    ∀ᵐ ω ∂μ, ∀ E, InCompletedTail (condDistrib Y X μ (X ω)) E →
      condDistrib Y X μ (X ω) E = 0 ∨ condDistrib Y X μ (X ω) Eᶜ = 0 := by
  let C := measurableCylinders (fun _ : ℕ => A)
  let _ : Countable C := count_cyl
  have he := ae_all_iff.mpr fun E : C =>
    converge_reports (μ:=μ) hx hy (MeasurableSet.of_mem_measurableCylinders E.property)
  have ht := ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr fun D : C =>
    ae_all_iff.mpr fun E : C => converge_reports (μ:=μ) hx hy
      ((MeasurableSet.of_mem_measurableCylinders E.property).inter
        ((MeasurableSet.of_mem_measurableCylinders D.property).preimage
          (show Measurable (dropLetters (A:=A) n) from Measurable.of_eval fun i =>
            measurable_pi_apply (n+i))))
  filter_upwards [ae_all_iff.mpr hcyl,he,ht] with ω hr hl hs E hE
  have hj := limits_join hc hp (condDistrib Y X μ (X ω)) _ hr (fun D h => hl ⟨D,h⟩)
    (fun n D hd T hh => hs n ⟨D,hd⟩ ⟨T,hh⟩)
  exact tail_zero_one _ (by positivity) ENNReal.ofReal_ne_top hj hE

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → B} {Y : Ω → A}

theorem at_atom [MeasurableSingletonClass B] (hx : Measurable X) (hy : Measurable Y)
    (w : B) {E : Set A} (he : MeasurableSet E) :
    μ.real (X ⁻¹' {w} ∩ Y ⁻¹' E) =
    μ.real (X ⁻¹' {w}) * (condDistrib Y X μ w).real E := by
  have h := setLIntegral_preimage_condDistrib hx (hy.aemeasurable (μ:=μ)) he
    (measurableSet_singleton w)
  have hh : (fun ω => condDistrib Y X μ (X ω) E) =ᵐ[μ.restrict (X ⁻¹' {w})]
      (fun _ => condDistrib Y X μ w E) := by
    filter_upwards [ae_restrict_mem (hx (measurableSet_singleton w))] with ω hω
    rw [show X ω = w from hω]
  rw [lintegral_congr_ae hh,setLIntegral_const,mul_comm] at h
  rw [Measure.real,← h,ENNReal.toReal_mul]
  rfl

omit [MeasurableSpace B] in
theorem atoms_pos [Countable B] (X : Ω → B) :
    ∀ᵐ ω ∂μ, 0 < μ.real (X ⁻¹' {X ω}) := by
  have h (b : B) : ∀ᵐ ω ∂μ, X ω = b → 0 < μ.real (X ⁻¹' {b}) := by
    by_cases hz : μ (X ⁻¹' {b}) = 0
    · have hh : ∀ᵐ ω ∂μ, ω ∉ X ⁻¹' {b} := ae_iff.mpr (by simp only [not_not]; exact hz)
      exact hh.mono fun _ h' he => (h' he).elim
    exact ae_of_all _ fun _ _ => ENNReal.toReal_pos hz (measure_ne_top _ _)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact hω (X ω) rfl

variable {S : Type*} [Fintype S]

theorem normalize (P : S → S → ℝ) (a b : S → ℝ) (z : ℝ) :
    pairMass P (fun i => a i/z) b = pairMass P a b / z := by
  unfold pairMass
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  ring

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {Ω A B S : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace A] [Fintype S] {μ : Measure Ω}
    {X : Ω → ℕ → B} {Y : Ω → ℕ → A}

def depends (X : Ω → ℕ → B) (Y : Ω → ℕ → A) (J : Set ℕ) (E : Set Ω) :=
  MeasurableSet E ∧ ∀ x y, (∀ i ∈ J, X x i = X y i ∧ Y x i = Y y i) → (x ∈ E ↔ y ∈ E)

def splits (P : S → S → ℝ) (μ : Measure Ω) (X : Ω → ℕ → B) (Y : Ω → ℕ → A) :=
  ∀ n : ℕ, 0 < n → ∃ u v : Set Ω → S → ℝ,
    (∀ E i, 0 ≤ u E i) ∧ (∀ D i, 0 ≤ v D i) ∧
    ∀ E D, depends X Y (Set.Iio n) E → depends X Y (Set.Ici n) D →
      μ.real (E ∩ D) = pairMass P (u E) (v D)

omit [MeasurableSpace B] [MeasurableSpace A] in
theorem depends_inter {J : Set ℕ} {E D : Set Ω} (he : depends X Y J E)
    (hd : depends X Y J D) : depends X Y J (E ∩ D) :=
  ⟨he.1.inter hd.1,fun x y h => and_congr (he.2 x y h) (hd.2 x y h)⟩

variable [MeasurableSingletonClass B]
omit [MeasurableSpace A] in
theorem report_split (hx : Measurable X) (Y : Ω → ℕ → A)
    (l n : ℕ) (w : Set.Iic l → B) :
    ∃ E D, depends X Y (Set.Iio n) E ∧ depends X Y (Set.Ici n) D ∧
      takeReports X l ⁻¹' {w} = E ∩ D := by
  let U := fun J : Set ℕ => {x | ∀ i : Set.Iic l, i.val ∈ J → X x i.val = w i}
  have h (J : Set ℕ) : depends X Y J (U J) := by
    constructor
    · unfold U
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        ((measurable_pi_apply i.val).comp hx) (measurableSet_singleton (w i))
    intro x y he
    exact ⟨fun hu i hi => (he i hi).1.symm.trans (hu i hi),
      fun hu i hi => (he i hi).1.trans (hu i hi)⟩
  refine ⟨_,_,h _,h _,?_⟩
  ext x
  constructor
  · intro he
    have he' : takeReports X l x = w := he
    exact ⟨fun i _ => congrFun he' i,fun i _ => congrFun he' i⟩
  intro he
  change takeReports X l x = w
  funext i
  exact (lt_or_ge i.val n).elim (he.1 i) (he.2 i)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {Ω A B S : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace A] [Fintype S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℕ → B} {Y : Ω → ℕ → A}
    [MeasurableSingletonClass B] [Countable B]
    [Fintype A] [StandardBorelSpace A] [Nonempty A]

omit [Fintype A] in
theorem cuts_of_splits {P : S → S → ℝ} (h : splits P μ X Y) (hx : Measurable X)
    (hy : Measurable Y) (l : ℕ) :
    ∀ᵐ ω ∂μ, finiteCuts P (condDistrib Y (takeReports X l) μ (takeReports X l ω)) := by
  filter_upwards [atoms_pos (μ:=μ) (takeReports X l)] with ω hw
  let w := takeReports X l ω
  let G := takeReports X l ⁻¹' {w}
  let z := μ.real G
  let Q := condDistrib Y (takeReports X l) μ w
  have hz : 0 < z := hw
  intro n hn E he hE D hd
  let F := dropLetters (A:=A) n ⁻¹' D
  have hm := MeasurableSet.of_mem_measurableCylinders he
  have hf : MeasurableSet F := (MeasurableSet.of_mem_measurableCylinders hd).preimage
    (show Measurable (dropLetters (A:=A) n) from Measurable.of_eval fun i => measurable_pi_apply (n+i))
  have h₁ : depends X Y (Set.Iio n) (Y ⁻¹' E) :=
    ⟨hy hm,fun x y hh => hE _ _ (fun i hi => (hh i hi).2)⟩
  have h₂ : depends X Y (Set.Ici n) (Y ⁻¹' F) := by
    refine ⟨hy hf,fun x y hh => ?_⟩
    have ht : dropLetters n (Y x) = dropLetters n (Y y) :=
      funext fun i => (hh (n+i) (Nat.le_add_right _ _)).2
    change dropLetters n (Y x) ∈ D ↔ dropLetters n (Y y) ∈ D
    rw [ht]
  obtain ⟨L,R,hL,hR,hg⟩ := report_split hx Y l n w
  obtain ⟨u,v,hu,hv,huv⟩ := h n hn
  let f := fun U i => u U i/z
  have hp (U V : Set Ω) (hU : depends X Y (Set.Iio n) U)
      (hV : depends X Y (Set.Ici n) V) : pairMass P (f U) (v V) = μ.real (U ∩ V)/z := by
    rw [huv _ _ hU hV]
    exact normalize P _ _ _
  have hg' : G = L ∩ R := hg
  have ht (T : Set (ℕ → A)) (hT : MeasurableSet T) :
      Q.real T = μ.real (G ∩ Y ⁻¹' T)/z := by
    have hs := at_atom (μ:=μ) (take_m hx l) hy w hT
    change μ.real (G ∩ Y ⁻¹' T) = z * Q.real T at hs
    rw [hs,mul_div_cancel_left₀ _ hz.ne']
  refine ⟨f (L ∩ Y ⁻¹' E),v (R ∩ Y ⁻¹' F),f L,v R,fun _ => div_nonneg (hu _ _) hz.le,
    hv _,fun _ => div_nonneg (hu _ _) hz.le,hv _,?_,?_,?_,?_⟩
  · rw [hp _ _ (depends_inter hL h₁) (depends_inter hR h₂),ht _ (hm.inter hf),hg',
      Set.preimage_inter,Set.inter_inter_inter_comm]
  · rw [hp _ _ (depends_inter hL h₁) hR,ht _ hm,hg',Set.inter_right_comm]
  · rw [hp _ _ hL (depends_inter hR h₂),ht _ hf,hg',Set.inter_assoc]
  rw [hp _ _ hL hR,← hg']
  exact (div_self hz.ne').symm

theorem posterior_of_splits {P : S → S → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (hx : Measurable X) (hy : Measurable Y) (h : splits P μ X Y) :
    ∀ᵐ ω ∂μ, ∀ E, InCompletedTail (condDistrib Y X μ (X ω)) E →
      condDistrib Y X μ (X ω) E = 0 ∨ condDistrib Y X μ (X ω) Eᶜ = 0 :=
  posterior_trivial hc hp hx hy (cuts_of_splits h hx hy)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ → B} {Y : Ω → ℕ → A}

def transition (P : A → A → ℝ) (μ : Measure Ω) (X : Ω → ℕ → B) (Y : Ω → ℕ → A) :=
  ∀ n : ℕ, 0 < n → ∀ E, depends X Y (Set.Iio n) E → ∀ i j,
    μ.real ((E ∩ {ω | Y ω (n-1) = i}) ∩ {ω | Y ω n = j}) =
      μ.real (E ∩ {ω | Y ω (n-1) = i}) * P i j

def screening (μ : Measure Ω) (X : Ω → ℕ → B) (Y : Ω → ℕ → A) :=
  ∀ n : ℕ, 0 < n → ∀ E D, depends X Y (Set.Iio n) E → depends X Y (Set.Ici n) D →
    ∀ j, μ.real ((E ∩ D) ∩ {ω | Y ω n = j}) =
      μ.real (E ∩ {ω | Y ω n = j}) *
      (μ.real (D ∩ {ω | Y ω n = j}) / μ.real {ω | Y ω n = j})

omit [MeasurableSpace B] in
theorem sum_states (hy : Measurable Y) (n : ℕ)
    {E : Set Ω} (he : MeasurableSet E) :
    μ.real E = ∑ i, μ.real (E ∩ {ω | Y ω n = i}) := by
  let F := fun i => E ∩ {ω | Y ω n = i}
  have hd : Set.PairwiseDisjoint (univ : Finset A) F := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij (hi.2.symm.trans hj.2)
  have hm (i : A) (_ : i ∈ univ) : MeasurableSet (F i) :=
    he.inter (((measurable_pi_apply n).comp hy) (measurableSet_singleton _))
  have hh : (⋃ i ∈ univ, F i) = E := by ext x; simp [F]
  exact (congrArg μ.real hh.symm).trans (measureReal_biUnion_finset hd hm)

omit [MeasurableSpace B] in
theorem markov_splits {P : A → A → ℝ} (hy : Measurable Y)
    (hp : transition P μ X Y) (hs : screening μ X Y) : splits P μ X Y := by
  intro n hn
  refine ⟨fun E i => μ.real (E ∩ {ω | Y ω (n-1) = i}),
    fun D j => μ.real (D ∩ {ω | Y ω n = j}) / μ.real {ω | Y ω n = j},
    fun _ _ => measureReal_nonneg,fun _ _ => div_nonneg measureReal_nonneg measureReal_nonneg,?_⟩
  intro E D he hd
  rw [sum_states hy n (he.1.inter hd.1),pairMass,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [hs n hn E D he hd j,← sum_mul]
  congr 1
  rw [sum_states hy (n-1) (E:= E ∩ {ω | Y ω n = j}) (he.1.inter
    (((measurable_pi_apply n).comp hy) (measurableSet_singleton j)))]
  refine sum_congr rfl fun i _ => ?_
  rw [Set.inter_right_comm]
  exact hp n hn E he i j


theorem posterior_markov [StandardBorelSpace A] [Nonempty A]
    [Countable B] [MeasurableSingletonClass B] {P : A → A → ℝ} {c : ℝ} (hc : 0 < c)
    (hb : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (hx : Measurable X) (hy : Measurable Y) (hp : transition P μ X Y) (hs : screening μ X Y) :
    ∀ᵐ ω ∂μ, ∀ E, InCompletedTail (condDistrib Y X μ (X ω)) E →
      condDistrib Y X μ (X ω) E = 0 ∨ condDistrib Y X μ (X ω) Eᶜ = 0 :=
  posterior_of_splits hc hb hx hy (markov_splits hy hp hs)

end Irregular.Posterior
end
end
#print axioms Irregular.Posterior.extend_bound
#print axioms Irregular.Posterior.arbitrary_future
#print axioms Irregular.Posterior.tail_zero_one
#print axioms Irregular.Posterior.pair_bounds
#print axioms Irregular.Posterior.pair_minorize
#print axioms Irregular.Posterior.cut_bound
#print axioms Irregular.Posterior.past_some
#print axioms Irregular.Posterior.limits_join
#print axioms Irregular.Posterior.take_m
#print axioms Irregular.Posterior.all_reports
#print axioms Irregular.Posterior.converge_reports
#print axioms Irregular.Posterior.count_cyl
#print axioms Irregular.Posterior.posterior_trivial
#print axioms Irregular.Posterior.at_atom
#print axioms Irregular.Posterior.atoms_pos
#print axioms Irregular.Posterior.normalize
#print axioms Irregular.Posterior.depends_inter
#print axioms Irregular.Posterior.report_split
#print axioms Irregular.Posterior.cuts_of_splits
#print axioms Irregular.Posterior.posterior_of_splits
#print axioms Irregular.Posterior.sum_states
#print axioms Irregular.Posterior.markov_splits
#print axioms Irregular.Posterior.posterior_markov
