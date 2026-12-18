import CodingReduction
import HistoryEnergy
import LetterGrid
import LongBudget
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Moments.SubGaussian
import PieceWalk
import ProductChannel
import ResetEnergy
import PairReset
import UniformApplication

section
open MeasureTheory Real Finset
noncomputable section
namespace Irregular.FinitePair
variable {I : Type*} [Fintype I] [DecidableEq I] (p q : I → ℝ)

def excess (i : I) := p i - min (p i) (q i)
def gap := ∑ i, excess p q i
def weight (i j : I) :=
  (if i = j then min (p i) (q i) else 0) + excess p q i * excess q p j / gap p q

omit [DecidableEq I] [Fintype I] in
theorem positive (i : I) : 0 ≤ excess p q i := sub_nonneg.mpr (min_le_left _ _)

omit [DecidableEq I] in
theorem gap_pos : 0 ≤ gap p q := sum_nonneg fun i _ => positive _ _ i

omit [DecidableEq I] in
theorem same_gap (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) : gap p q = gap q p := by
  simp only [gap,excess,sum_sub_distrib,hp,hq]
  simp only [min_comm]

omit [DecidableEq I] in
theorem gap_distance (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    2 * gap p q = ∑ i, |p i - q i| := by
  rw [two_mul]
  have h : gap p q + gap q p = ∑ i, |p i - q i| := by
    rw [gap,gap,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (p i) (q i) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),excess,excess,min_eq_left h,min_eq_right h]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr h),excess,excess,min_eq_right h,min_eq_left h]
    ring
  rwa [← same_gap p q hp hq] at h

theorem weight_nonneg (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (i j : I) :
    0 ≤ weight p q i j := by
  refine add_nonneg ?_ (div_nonneg (mul_nonneg (positive _ _ _) (positive _ _ _)) (gap_pos _ _))
  split
  · exact le_min (hp _) (hq _)
  exact le_rfl

theorem diagonal (i : I) : weight p q i i = min (p i) (q i) := by
  rcases le_total (p i) (q i) with h|h
  · simp [weight,excess,min_eq_left h]
  simp [weight,excess,min_eq_left h]

theorem transpose (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (i j : I) :
    weight p q i j = weight q p j i := by
  simp only [weight,same_gap p q hp hq,mul_comm (excess p q i)]
  by_cases h : i = j
  · subst i
    rw [min_comm]
  simp [h,Ne.symm h]

theorem row_sum (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (i : I) :
    ∑ j, weight p q i j = p i := by
  simp only [weight,sum_add_distrib,← sum_div,← mul_sum]
  change _ + excess p q i * gap q p / gap p q = p i
  rw [← same_gap p q hp hq]
  have ht : (∑ j : I, if i = j then min (p i) (q i) else 0) = min (p i) (q i) := by simp
  rw [ht]
  by_cases h : gap p q = 0
  · have h₁ := single_le_sum (f:=excess p q) (fun j _ => positive p q j) (mem_univ i)
    have h₂ := le_antisymm (h₁.trans h.le) (positive p q i)
    rw [h₂,zero_mul,zero_div,add_zero]
    exact (sub_eq_zero.mp h₂).symm
  rw [mul_div_cancel_right₀ _ h,excess]
  ring

theorem col_sum (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (j : I) :
    ∑ i, weight p q i j = q j := by
  simp_rw [transpose p q hp hq]
  exact row_sum q p hq hp j

theorem mismatch (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    (∑ i, ∑ j, if i = j then 0 else weight p q i j) = (∑ i, |p i-q i|)/2 := by
  rw [← gap_distance p q hp hq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),gap]
  refine sum_congr rfl fun i _ => ?_
  have h (j : I) : (if i = j then 0 else weight p q i j) =
      weight p q i j - (if i = j then weight p q i i else 0) := by
    by_cases he : i = j
    · subst j
      simp
    simp [he]
  simp only [h,sum_sub_distrib,row_sum p q hp hq,diagonal]
  simp [excess]

end Irregular.FinitePair
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.FinitePair
open scoped Classical
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

theorem weight_measurable {p q : Ω → I → ℝ} (hp : ∀ i, Measurable fun ω => p ω i)
    (hq : ∀ i, Measurable fun ω => q ω i) (i j : I) :
    Measurable fun ω => weight (p ω) (q ω) i j := by
  have he (i : I) : Measurable fun ω => excess (p ω) (q ω) i :=
    (hp i).sub ((hp i).min (hq i))
  have h' (j : I) : Measurable fun ω => excess (q ω) (p ω) j :=
    (hq j).sub ((hq j).min (hp j))
  have hgap : Measurable fun ω => gap (p ω) (q ω) :=
    Finset.measurable_fun_sum _ (fun i _ => he i)
  refine Measurable.add ?_ (((he i).mul (h' j)).div hgap)
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact (hp i).min (hq i)
  simp only [ite_eq_right h]
  exact measurable_const

variable [MeasurableSpace I] [MeasurableSingletonClass I]

def pairMeasure (p q : I → ℝ) : Measure (I × I) :=
  Measure.sum (fun z : I × I => ENNReal.ofReal (weight p q z.1 z.2) • Measure.dirac z)

theorem event (p q : I → ℝ) (E : Set (I × I)) :
    pairMeasure p q E =
      ∑ i, ∑ j, if (i,j) ∈ E then ENNReal.ofReal (weight p q i j) else 0 := by
  classical
  rw [pairMeasure,Measure.sum_apply _ (Set.to_countable E).measurableSet,tsum_fintype,
    Fintype.sum_prod_type]
  simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator]

def kernel (p q : Ω → I → ℝ) (hp : ∀ i, Measurable fun ω => p ω i)
    (hq : ∀ i, Measurable fun ω => q ω i) : Kernel Ω (I × I) where
  toFun := fun ω => pairMeasure (p ω) (q ω)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro E _
    simp only [event]
    refine Finset.measurable_fun_sum _ (fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_)
    by_cases h : (i,j) ∈ E
    · simp only [ite_eq_left h]
      exact (weight_measurable hp hq i j).ennreal_ofReal
    simp only [ite_eq_right h]
    exact measurable_const

variable {p q : I → ℝ}
theorem event_real (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (E : Set (I × I)) :
    pairMeasure p q E = ENNReal.ofReal (∑ i, ∑ j, if (i,j) ∈ E then weight p q i j else 0) := by
  classical
  have h (i j : I) : 0 ≤ if (i,j) ∈ E then weight p q i j else 0 := by
    split
    · exact weight_nonneg p q hp hq _ _
    exact le_rfl
  rw [event,ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg (fun j _ => h i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => h i j)]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

theorem off_diagonal (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∑ i, p i = 1) (hv : ∑ i, q i = 1) :
    pairMeasure p q {z | z.1 ≠ z.2} = ENNReal.ofReal ((∑ i, |p i-q i|)/2) := by
  rw [event_real hp hq,← mismatch p q hu hv]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h]

theorem prob (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∑ i, p i = 1) (hv : ∑ i, q i = 1) :
    IsProbabilityMeasure (pairMeasure p q) := by
  constructor
  rw [event_real hp hq]
  simp [row_sum p q hu hv,hu]

theorem left (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∑ i, p i = 1) (hv : ∑ i, q i = 1) (i : I) :
    (pairMeasure p q).map Prod.fst {i} = ENNReal.ofReal (p i) := by
  rw [Measure.map_apply measurable_fst (measurableSet_singleton _),event_real hp hq]
  congr 1
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simpa using row_sum p q hu hv i
  intro j _ hj
  simp [hj]

theorem right (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∑ i, p i = 1) (hv : ∑ i, q i = 1) (j : I) :
    (pairMeasure p q).map Prod.snd {j} = ENNReal.ofReal (q j) := by
  rw [Measure.map_apply measurable_snd (measurableSet_singleton _),event_real hp hq]
  congr 1
  rw [sum_comm,sum_eq_single_of_mem j (mem_univ _)]
  · simpa using col_sum p q hu hv j
  intro i _ hi
  simp [hi]

theorem markov {P Q : Ω → I → ℝ}
    (hp : ∀ i, Measurable fun ω => P ω i) (hq : ∀ i, Measurable fun ω => Q ω i)
    (hu : ∀ ω i, 0 ≤ P ω i) (hv : ∀ ω i, 0 ≤ Q ω i)
    (hs : ∀ ω, ∑ i, P ω i = 1) (ht : ∀ ω, ∑ i, Q ω i = 1) :
    IsMarkovKernel (kernel P Q hp hq) :=
  ⟨fun ω => prob (hu ω) (hv ω) (hs ω) (ht ω)⟩

end Irregular.FinitePair
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.FinitePair
open scoped Classical
variable {I Ω : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace Ω] (P Q : Kernel Ω I) [IsMarkovKernel P] [IsMarkovKernel Q]

theorem mass_sum (ν : Measure I) [IsProbabilityMeasure ν] :
    ∑ i, ν.real {i} = 1 := by
  have h : Set.PairwiseDisjoint (↑(univ : Finset I)) (fun i => ({i} : Set I)) := by
    intro i _ j _ hij
    exact Set.disjoint_singleton.mpr hij
  rw [← measureReal_biUnion_finset h (fun _ _ => measurableSet_singleton _)]
  have hU : (⋃ b : I, ({b} : Set I)) = Set.univ := by ext; simp
  simp [hU]

omit [IsMarkovKernel P] [Fintype I] in
theorem mass_measurable (i : I) : Measurable fun ω => (P ω).real {i} :=
  (P.measurable_coe (measurableSet_singleton _)).ennreal_toReal

def couple : Kernel Ω (I × I) :=
  kernel (fun ω i => (P ω).real {i}) (fun ω i => (Q ω).real {i})
    (mass_measurable P) (mass_measurable Q)

instance couple_prob : IsMarkovKernel (couple P Q) :=
  markov (mass_measurable P) (mass_measurable Q) (fun _ _ => measureReal_nonneg)
    (fun _ _ => measureReal_nonneg) (fun ω => mass_sum (P ω)) (fun ω => mass_sum (Q ω))

theorem fst (ω : Ω) : (couple P Q ω).map Prod.fst = P ω := by
  apply Measure.ext_of_singleton
  intro i
  exact (left (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
    (mass_sum (P ω)) (mass_sum (Q ω)) i).trans (ENNReal.ofReal_toReal (measure_ne_top _ _))

theorem snd (ω : Ω) : (couple P Q ω).map Prod.snd = Q ω := by
  apply Measure.ext_of_singleton
  intro i
  exact (right (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
    (mass_sum (P ω)) (mass_sum (Q ω)) i).trans (ENNReal.ofReal_toReal (measure_ne_top _ _))

theorem mismatch_prob (ω : Ω) :
    (couple P Q ω).real {z | z.1 ≠ z.2} =
      (∑ i, |(P ω).real {i} - (Q ω).real {i}|)/2 := by
  have h := off_diagonal (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
    (mass_sum (P ω)) (mass_sum (Q ω))
  exact (congrArg ENNReal.toReal h).trans
    (ENNReal.toReal_ofReal (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)))

end Irregular.FinitePair
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.FinitePair

variable {I Ω X Y : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]

theorem project {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (L : Kernel Ω (I × X)) [IsMarkovKernel L]
    (K : Kernel Ω Z) [IsMarkovKernel K] (R : Kernel (Ω × Z) W) [IsMarkovKernel R]
    {f : Z → I} (hf : Measurable f) {g : W → X} (hg : Measurable g)
    (ω : Ω) (hK : (K ω).map f = L.fst ω)
    (hR : ∀ z, (R (ω,z)).map g = L.condKernel (ω,f z)) :
    ((K ⊗ₖ R) ω).map (fun z => (f z.1,g z.2)) = L ω := by
  ext E he
  have hm : Measurable fun z : Z × W => (f z.1,g z.2) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  rw [Measure.map_apply hm he,Kernel.compProd_apply (hm he)]
  have h := Kernel.disintegrate L L.condKernel
  conv_rhs => rw [← h,Kernel.compProd_apply he,← hK,lintegral_map
    (Kernel.measurable_kernel_prodMk_left' he ω) hf]
  refine lintegral_congr (fun z => ?_)
  rw [← hR z,Measure.map_apply hg (he.preimage measurable_prodMk_left)]
  rfl

variable (L : Kernel Ω (I × X)) (R : Kernel Ω (I × Y)) [IsMarkovKernel L] [IsMarkovKernel R]

def refinePair : Kernel (Ω × (I × I)) (X × Y) :=
  (L.condKernel.comap (fun z => (z.1,z.2.1)) (by fun_prop)) ×ₖ
    (R.condKernel.comap (fun z => (z.1,z.2.2)) (by fun_prop))

instance refinePair_markov : IsMarkovKernel (refinePair L R) := by
  unfold refinePair
  infer_instance

def lift : Kernel Ω ((I × I) × (X × Y)) :=
  couple L.fst R.fst ⊗ₖ refinePair L R

instance lift_markov : IsMarkovKernel (lift L R) := by
  unfold lift
  infer_instance

theorem lift_left (ω : Ω) :
    (lift L R ω).map (fun z => (z.1.1,z.2.1)) = L ω := by
  apply project L (couple L.fst R.fst) (refinePair L R) measurable_fst measurable_fst ω
    (fst _ _ _)
  intro z
  rw [refinePair,Kernel.prod_apply]
  exact (measurePreserving_fst (μ:=L.condKernel (ω,z.1)) (ν:=R.condKernel (ω,z.2))).map_eq

theorem lift_right (ω : Ω) :
    (lift L R ω).map (fun z => (z.1.2,z.2.2)) = R ω := by
  apply project R (couple L.fst R.fst) (refinePair L R) measurable_snd measurable_snd ω
    (snd _ _ _)
  intro z
  rw [refinePair,Kernel.prod_apply]
  exact (measurePreserving_snd (μ:=L.condKernel (ω,z.1)) (ν:=R.condKernel (ω,z.2))).map_eq

theorem lift_error (ω : Ω) :
    (lift L R ω).real {z | z.1.1 ≠ z.1.2} =
      (∑ i, |(L.fst ω).real {i} - (R.fst ω).real {i}|)/2 := by
  rw [← mismatch_prob L.fst R.fst ω]
  exact congrArg ENNReal.toReal (Kernel.compProd_preimage_fst
    (Set.to_countable {z : I × I | z.1 ≠ z.2}).measurableSet _ (refinePair L R) ω)

end Irregular.FinitePair
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.FinitePair

variable {I Ω X Y : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : Ω × X → I} (hf : Measurable f)

omit [StandardBorelSpace X] [Nonempty X] [Fintype I] [MeasurableSingletonClass I] in
theorem graph_measurable (hf : Measurable f) :
    Measurable (fun ω => μ.map (fun x => (f (ω,x),x))) := by
  have h := (Measure.measurable_map (fun z : Ω × X => (f z,z.2)) (hf.prodMk measurable_snd)).comp
    (show Measurable (fun ω : Ω => μ.map (Prod.mk ω)) from Measurable.map_prodMk_left)
  simp only [Function.comp_def,Measure.map_map (hf.prodMk measurable_snd) measurable_prodMk_left] at h
  exact h

def graph (hf : Measurable f) : Kernel Ω (I × X) :=
  ⟨_,graph_measurable μ hf⟩

instance graph_prob (hf : Measurable f) : IsMarkovKernel (graph μ hf) := by
  constructor
  intro ω
  have hm : Measurable (fun x => (f (ω,x),x)) := (hf.comp measurable_prodMk_left).prodMk measurable_id
  constructor
  change μ.map (fun x => (f (ω,x),x)) Set.univ = 1
  rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]

omit [StandardBorelSpace X] [Nonempty X] [Fintype I] [MeasurableSingletonClass I] in
theorem graph_fst (hf : Measurable f) (ω : Ω) :
    (graph μ hf).fst ω = μ.map (fun x => f (ω,x)) := by
  rw [Kernel.fst_apply]
  change (μ.map (fun x => (f (ω,x),x))).map Prod.fst = _
  rw [Measure.map_map measurable_fst (show Measurable (fun x => (f (ω,x),x)) from (hf.comp measurable_prodMk_left).prodMk measurable_id)]
  rfl

omit [StandardBorelSpace X] [Nonempty X] [Fintype I] [MeasurableSingletonClass I] in
theorem graph_snd (hf : Measurable f) (ω : Ω) :
    (graph μ hf ω).map Prod.snd = μ := by
  change (μ.map (fun x => (f (ω,x),x))).map Prod.snd = _
  rw [Measure.map_map measurable_snd (show Measurable (fun x => (f (ω,x),x)) from (hf.comp measurable_prodMk_left).prodMk measurable_id)]
  exact Measure.map_id

omit [StandardBorelSpace X] [Nonempty X] in
theorem graph_ae (hf : Measurable f) (ω : Ω) :
    ∀ᵐ z ∂graph μ hf ω, z.1 = f (ω,z.2) := by
  have hm : Measurable (fun x => (f (ω,x),x)) :=
    (hf.comp measurable_prodMk_left).prodMk measurable_id
  change ∀ᵐ z ∂μ.map (fun x => (f (ω,x),x)), z.1 = f (ω,z.2)
  have hs : MeasurableSet {z : I × X | z.1 = f (ω,z.2)} := measurableSet_eq_fun measurable_fst
    (hf.comp (measurable_const.prodMk measurable_snd))
  rw [ae_map_iff hm.aemeasurable hs]
  exact ae_of_all _ fun _ => rfl

end Irregular.FinitePair
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.FinitePair

variable {I Ω X Y : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : Ω × X → I} {g : Ω × Y → I}


set_option maxHeartbeats 800000 in
theorem match_observations (hf : Measurable f) (hg : Measurable g) :
    ∃ K : Kernel Ω (X × Y), IsMarkovKernel K ∧ ∀ ω : Ω,
      (K ω).map Prod.fst = μ ∧ (K ω).map Prod.snd = ν ∧
      (K ω).real {z | f (ω,z.1) ≠ g (ω,z.2)} =
        (∑ i, |μ.real {x | f (ω,x) = i} - ν.real {y | g (ω,y) = i}|) / 2 := by
  let L := graph μ hf
  let R := graph ν hg
  let J := lift L R
  refine ⟨J.snd,by infer_instance,fun ω => ?_⟩
  let a := fun z : (I × I) × (X × Y) => (z.1.1,z.2.1)
  let b := fun z : (I × I) × (X × Y) => (z.1.2,z.2.2)
  have ha : MeasurePreserving a (J ω) (L ω) := ⟨by unfold a;fun_prop,lift_left L R ω⟩
  have hb : MeasurePreserving b (J ω) (R ω) := ⟨by unfold b;fun_prop,lift_right L R ω⟩
  rw [Kernel.snd_apply]
  refine ⟨?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst measurable_snd,← graph_snd μ hf ω]
    exact (Measure.map_map measurable_snd ha.measurable).symm.trans (congrArg
      (fun ρ => Measure.map Prod.snd ρ) ha.map_eq)
  · rw [Measure.map_map measurable_snd measurable_snd,← graph_snd ν hg ω]
    exact (Measure.map_map measurable_snd hb.measurable).symm.trans (congrArg
      (fun ρ => Measure.map Prod.snd ρ) hb.map_eq)
  have h₁ : Measurable (fun x => f (ω,x)) := hf.comp measurable_prodMk_left
  have h₂ : Measurable (fun y => g (ω,y)) := hg.comp measurable_prodMk_left
  have he : MeasurableSet {z : X × Y | f (ω,z.1) ≠ g (ω,z.2)} :=
    (measurableSet_eq_fun (h₁.comp measurable_fst) (h₂.comp measurable_snd)).compl
  have h : (J ω).real (Prod.snd ⁻¹' {z : X × Y | f (ω,z.1) ≠ g (ω,z.2)}) =
      (J ω).real {z | z.1.1 ≠ z.1.2} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ha.quasiMeasurePreserving.ae (graph_ae μ hf ω),
      hb.quasiMeasurePreserving.ae (graph_ae ν hg ω)] with z hz hz'
    change z.1.1 = f (ω,z.2.1) at hz
    change z.1.2 = g (ω,z.2.2) at hz'
    exact propext (by simp only [Set.mem_preimage,Set.mem_ofPred_eq,hz,hz'])
  have hh : ((J ω).map Prod.snd).real {z : X × Y | f (ω,z.1) ≠ g (ω,z.2)} =
      (J ω).real (Prod.snd ⁻¹' {z : X × Y | f (ω,z.1) ≠ g (ω,z.2)}) :=
    congrArg ENNReal.toReal (Measure.map_apply measurable_snd he)
  rw [hh,h]
  have h' := lift_error L R ω
  unfold L R at h'
  rw [graph_fst,graph_fst] at h'
  refine h'.trans ?_
  simp only [Measure.real,Measure.map_apply h₁ (measurableSet_singleton _),
    Measure.map_apply h₂ (measurableSet_singleton _)]
  rfl

end Irregular.FinitePair
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.FinitePair

variable {I κ : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [StandardBorelSpace I] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (m : Measure ℝ) [IsProbabilityMeasure m] (p : Measure I) [IsProbabilityMeasure p]
    (bin : ℝ → κ) (label : ℝ → I)

def wrong (w : ℝ) := {z : ℝ × ℝ × I |
  (bin z.1,label (Int.fract (w*z.1))) ≠ (bin z.2.1,z.2.2)}

theorem step (hb : Measurable bin) (hl : Measurable label) :
    ∃ K : Kernel ℝ (ℝ × ℝ × I), IsMarkovKernel K ∧ ∀ w : ℝ,
      (K w).map Prod.fst = m ∧ (K w).map Prod.snd = m.prod p ∧
      (K w).real (wrong bin label w) =
        (∑ i, ∑ j, |m.real {t | bin t = j ∧ label (Int.fract (w*t)) = i} -
          m.real {t | bin t = j} * p.real {i}|)/2 := by
  have hmono : Monotone (fun x : ℝ => (⌊x⌋:ℝ)) :=
    fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)
  have hfract : Measurable (Int.fract : ℝ → ℝ) := measurable_id.sub hmono.measurable
  let f := fun z : ℝ × ℝ => (bin z.2,label (Int.fract (z.1*z.2)))
  let g := fun z : ℝ × ℝ × I => (bin z.2.1,z.2.2)
  have hf : Measurable f := (hb.comp measurable_snd).prodMk
    (hl.comp (hfract.comp (measurable_fst.mul measurable_snd)))
  have hg : Measurable g := (hb.comp (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)
  obtain ⟨K,hK,he⟩ := match_observations m (m.prod p) hf hg
  refine ⟨K,hK,fun w => ⟨(he w).1,(he w).2.1,(he w).2.2.trans ?_⟩⟩
  rw [Fintype.sum_prod_type,sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hf' : {t | f (w,t) = (j,i)} = {t | bin t = j ∧ label (Int.fract (w*t)) = i} := by
    ext
    simp [f]
  have hg' : {z | g (w,z) = (j,i)} = {t | bin t = j} ×ˢ ({i} : Set I) := by
    ext
    simp [g]
  rw [hf',hg',Measure.real,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

end Irregular.FinitePair
end
end

section
open MeasureTheory Real Finset
noncomputable section
namespace Irregular.BandLaw
variable {m : Measure ℝ} (l : BandLaw m)

def input (D : Set ℝ) (u : ℝ) : ℂ :=
  ((exp ⁻¹' D).indicator (logDensity l.ρ) u : ℝ)

theorem input_square {D : Set ℝ} (hD : MeasurableSet D) :
    Measurable (l.input D) ∧ Integrable (fun u => ‖l.input D u‖^2) ∧
    (∀ u, u ∉ Set.Icc (-l.H) l.H → l.input D u = 0) ∧
    (∫ u, ‖l.input D u‖^2) ≤ l.d*l.M*m.real D := by
  let f := (exp ⁻¹' D).indicator (logDensity l.ρ)
  have hd := hD.preimage Real.measurable_exp
  have hi : Integrable f := (logDensity_integrable l.hi).indicator hd
  have he (u : ℝ) : ‖l.input D u‖^2 = f u ^ 2 := by
    rw [input,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hb (u : ℝ) : f u ^ 2 ≤ l.d*l.M*f u := by
    by_cases h : u ∈ exp ⁻¹' D
    · simp only [f,Set.indicator_of_mem h,sq]
      have hu := logDensity_bounds l.ha l.had l.hb l.hs u
      exact mul_le_mul_of_nonneg_right hu.2 hu.1
    simp [f,h]
  have hj : Integrable (fun u => f u ^ 2) := by
    refine (hi.const_mul (l.d*l.M)).mono' (hi.1.pow 2) ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb u
  simp only [he]
  refine ⟨Complex.measurable_ofReal.comp ((logDensity_measurable l.hr).indicator hd),hj,?_,?_⟩
  · intro u hu
    have hv : exp u ∉ Set.Icc l.a l.d := by
      rintro ⟨h,h'⟩
      have hl := log_le_log l.ha h
      have hr := log_le_log (exp_pos u) h'
      rw [log_exp] at hl hr
      exact hu ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hl),
        hr.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    by_cases h : u ∈ exp ⁻¹' D <;> simp [input,h,logDensity,l.hs (exp u) hv]
  have h := integral_mono hj (hi.const_mul (l.d*l.M)) hb
  rw [integral_const_mul,show (∫ u, f u) = m.real D from
    (integral_indicator hd).trans ((log_bin_mass l.ha l.hs hD).trans (l.weight hD).symm)] at h
  exact h

def discrepancy (D : Set ℝ) (h : ℝ → ℂ) (s x : ℝ) :=
  ‖∫ u, logSignal (l.input D) h s x u‖

theorem bin_error {D : Set ℝ} (hD : MeasurableSet D)
    {h : ℝ → ℂ} {C : ℝ} (ho : OscillationBound l.a l.d l.ρ h C) (s : ℝ) :
    IntegrableOn (fun x => l.ρ x * (l.discrepancy D h s x)^2) (Set.Ioc l.a l.d) ∧
    (∫ x in Set.Ioc l.a l.d, l.ρ x * (l.discrepancy D h s x)^2) ≤
      C * exp l.H * exp (-s) * (l.d*l.M*m.real D) := by
  obtain ⟨hm,hi,hz,he⟩ := l.input_square hD
  obtain ⟨_,hj,hk⟩ := ho.2 _ s _ hm hi hz
  exact ⟨hj,hk.trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg ho.1 (exp_pos _).le) (exp_pos _).le))⟩

end Irregular.BandLaw
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.BandLaw
variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)

private theorem weighted_error {a d A : ℝ} {ρ f : ℝ → ℝ}
    (hr : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hm : m = (volume.restrict (Set.Ioc a d)).withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hf : Measurable f) (hi : IntegrableOn (fun x => ρ x*f x^2) (Set.Ioc a d))
    (he : (∫ x in Set.Ioc a d, ρ x*f x^2) ≤ A) :
    Integrable f m ∧ (∫ x, f x ∂m)^2 ≤ A := by
  have hfin : ∀ᵐ x ∂volume.restrict (Set.Ioc a d), ENNReal.ofReal (ρ x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have ht : Integrable (fun x => f x^2) m ∧ (∫ x, f x^2 ∂m) ≤ A := by
    rw [hm,integrable_withDensity_iff_integrable_smul' hr.ennreal_ofReal hfin,
      integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal hfin]
    simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
    exact ⟨hi,he⟩
  have h₂ : MemLp f 2 m := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ht.1
  exact ⟨h₂.integrable (by norm_num),le_trans
    (sub_nonneg.mp ((variance_eq_sub h₂) ▸ variance_nonneg _ _)) ht.2⟩

variable {h : ℝ → ℂ} {C : ℝ}

theorem first_moment {D : Set ℝ} (hD : MeasurableSet D) (hh : Measurable h)
    (ho : OscillationBound l.a l.d l.ρ h C) (s : ℝ) :
    Integrable (l.discrepancy D h s) m ∧
    (∫ x, l.discrepancy D h s x ∂m)^2 ≤
      C * exp l.H * exp (-s) * (l.d*l.M*m.real D) := by
  have hf := (l.input_square hD).1
  have hj : Measurable fun z : ℝ × ℝ => logSignal (l.input D) h s z.1 z.2 := by
    unfold logSignal
    fun_prop
  have he := l.bin_error hD ho s
  exact weighted_error l.hr (fun x => (l.hb x).1) l.restricted
    hj.stronglyMeasurable.integral_prod_right'.measurable.norm he.1 he.2

theorem total_error {ι : Type*} (T : Finset ι) (D : ι → Set ℝ)
    (hD : ∀ i ∈ T, MeasurableSet (D i)) (hd : Set.PairwiseDisjoint (↑T) D)
    (hh : Measurable h) (ho : OscillationBound l.a l.d l.ρ h C) (s : ℝ) :
    (∫ x, ∑ i ∈ T, l.discrepancy (D i) h s x ∂m)^2 ≤
      T.card * (C * exp l.H * exp (-s) * (l.d*l.M)) := by
  have he (i) (hi : i ∈ T) := l.first_moment (hD i hi) hh ho s
  rw [integral_finsetSum _ (fun i hi => (he i hi).1)]
  have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => ∫ x, l.discrepancy (D i) h s x ∂m)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  apply (sum_le_sum fun i hi => (he i hi).2).trans
  rw [← mul_sum,← mul_sum,← measureReal_biUnion_finset hd hD]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (mul_nonneg (l.ha.le.trans l.had) l.height) measureReal_le_one)
    (mul_nonneg (mul_nonneg ho.1 (exp_pos _).le) (exp_pos _).le)

end Irregular.BandLaw
end
end

section
open MeasureTheory Real Finset
noncomputable section
namespace Irregular.BandLaw
open scoped Classical
variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)

def indicatorWave {I : Type*} (label : ℝ → I) (i : I) (p : ℝ) (x : ℝ) : ℂ :=
  ((if label (Int.fract x) = i then 1 else 0 : ℝ) - p : ℝ)

/-- The unnormalized discrepancy summed over any finite disjoint bins.
The constant is uniform in the bins, their number and the incoming scale. -/
theorem label_discrepancy {I : Type*} [Fintype I] {a b : I → ℝ} {label : ℝ → I}
    (part : LabelPartition univ a b label)
    (cuts : ∀ i ∈ (univ : Finset I), 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (i : I) {κ : Type*} :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : Finset κ) (D : κ → Set ℝ),
      (∀ j ∈ T, MeasurableSet (D j)) → Set.PairwiseDisjoint (↑T) D → ∀ s : ℝ,
      (∫ x, ∑ j ∈ T, l.discrepancy (D j) (indicatorWave label i (b i-a i)) s x ∂m)^2 ≤
        T.card * K * exp (-s) := by
  let W := fun j : I => (if j = i then (1:ℝ) else 0) + (1-(b i-a i))
  have hw : ∑ j, (b j-a j)*W j = 1 := by
    simp only [W,mul_add,sum_add_distrib,← sum_mul,partition_length part cuts]
    simp [mul_ite]
  let C := modeCost (∑ j, ‖channelCenter W 1 j‖ / π) l.M
  have he : (fun x => ((W (label (Int.fract x))/1-1 : ℝ) : ℂ)) =
      indicatorWave label i (b i-a i) := by
    funext x
    unfold indicatorWave W
    rw [div_one]
    congr 1
    ring
  have ho := label_oscillation l.ha l.had l.height l.hr (ae_of_all _ l.hb)
    part cuts W zero_lt_one hw
  have hh := label_likelihood_measurable part W 1
  rw [he] at ho hh
  refine ⟨C * exp l.H * (l.d*l.M),mul_nonneg (mul_nonneg ho.1 (exp_pos _).le)
    (mul_nonneg (l.ha.le.trans l.had) l.height),?_⟩
  intro T D hD hd s
  apply (l.total_error T D hD hd hh ho s).trans_eq
  change (T.card:ℝ) * (C * exp l.H * exp (-s) * (l.d*l.M)) = _
  ring

end Irregular.BandLaw
end
end

section
open MeasureTheory Real Finset
noncomputable section
namespace Irregular.BandLaw
open scoped Classical
variable {m : Measure ℝ} (l : BandLaw m)
    {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] {label : ℝ → I}

theorem input_mass {D : Set ℝ} (hd : MeasurableSet D) :
    Integrable (l.input D) ∧ (∫ u, l.input D u) = (m.real D : ℂ) := by
  have hh := hd.preimage Real.measurable_exp
  refine ⟨((logDensity_integrable l.hi).indicator hh).ofReal,?_⟩
  unfold input
  rw [integral_complex_ofReal,integral_indicator hh,log_bin_mass l.ha l.hs hd,l.weight hd]

theorem discrepancy_eq (hl : Measurable label) (i : I) (p s x : ℝ)
    {D : Set ℝ} (hd : MeasurableSet D) :
    l.discrepancy D (indicatorWave label i p) s x =
      |m.real {t | t ∈ D ∧ label (Int.fract (exp s*x*t)) = i} - m.real D*p| := by
  have hmono : Monotone (fun x : ℝ => (⌊x⌋:ℝ)) :=
    fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)
  have hfract : Measurable (Int.fract : ℝ → ℝ) := measurable_id.sub hmono.measurable
  let U := {t | t ∈ D ∧ label (Int.fract (exp s*x*t)) = i}
  have hm : Measurable (fun t : ℝ => label (Int.fract (exp s*x*t))) :=
    hl.comp (hfract.comp (measurable_const.mul measurable_id))
  have hu : MeasurableSet U := hd.inter (hm (measurableSet_singleton _))
  have he : logSignal (l.input D) (indicatorWave label i p) s x =
      fun u => l.input U u - l.input D u * (p:ℂ) := by
    funext u
    have hh : exp (s+u)*x = exp s*x*exp u := by rw [exp_add,mul_right_comm]
    by_cases h : exp u ∈ D
    · by_cases hi : label (Int.fract (exp s*x*exp u)) = i
      · have hU : exp u ∈ U := ⟨h,hi⟩
        simp [logSignal,indicatorWave,input,hh,hi,hU,h]
        ring
      have hU : exp u ∉ U := fun hy => hi hy.2
      simp [logSignal,indicatorWave,input,hh,hi,hU,h]
      ring
    have hU : exp u ∉ U := fun hy => h hy.1
    simp [logSignal,input,hU,h]
  rw [discrepancy,he,integral_sub (l.input_mass hu).1 ((l.input_mass hd).1.mul_const _),
    integral_mul_const,(l.input_mass hu).2,(l.input_mass hd).2,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

end Irregular.BandLaw
end
end

section
open MeasureTheory Real Finset
noncomputable section
namespace Irregular.BandLaw
open scoped Classical
variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
  {I : Type*} [Fintype I] {a b : I → ℝ} {label : ℝ → I}
  (part : LabelPartition univ a b label)
  (cuts : ∀ i ∈ (univ : Finset I), 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)

include part cuts in
theorem uniform_label (i : I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type*} (T : Finset κ) (D : κ → Set ℝ),
      (∀ j ∈ T, MeasurableSet (D j)) → Set.PairwiseDisjoint (↑T) D → ∀ s : ℝ,
      Integrable (fun x => ∑ j ∈ T, l.discrepancy (D j) (indicatorWave label i (b i-a i)) s x) m ∧
      (∫ x, ∑ j ∈ T, l.discrepancy (D j) (indicatorWave label i (b i-a i)) s x ∂m)^2 ≤
        T.card * K * exp (-s) := by
  let W := fun j : I => (if j = i then (1:ℝ) else 0) + (1-(b i-a i))
  have hw : ∑ j, (b j-a j)*W j = 1 := by
    simp only [W,mul_add,sum_add_distrib,← sum_mul,partition_length part cuts]
    simp [mul_ite]
  let C := modeCost (∑ j, ‖channelCenter W 1 j‖ / π) l.M
  have he : (fun x => ((W (label (Int.fract x))/1-1 : ℝ) : ℂ)) =
      indicatorWave label i (b i-a i) := by
    funext x
    unfold indicatorWave W
    rw [div_one]
    congr 1
    ring
  have ho := label_oscillation l.ha l.had l.height l.hr (ae_of_all _ l.hb)
    part cuts W zero_lt_one hw
  have hh := label_likelihood_measurable part W 1
  rw [he] at ho hh
  refine ⟨C * exp l.H * (l.d*l.M),mul_nonneg (mul_nonneg ho.1 (exp_pos _).le)
    (mul_nonneg (l.ha.le.trans l.had) l.height),?_⟩
  intro κ T D hD hd s
  refine ⟨integrable_finsetSum _ (fun j hj => (l.first_moment (hD j hj) hh ho s).1),?_⟩
  apply (l.total_error T D hD hd hh ho s).trans_eq
  change (T.card:ℝ) * (C * exp l.H * exp (-s) * (l.d*l.M)) = _
  ring


include part cuts in
theorem joint_error :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type*} (T : Finset κ) (D : κ → Set ℝ),
      (∀ j ∈ T, MeasurableSet (D j)) → Set.PairwiseDisjoint (↑T) D → ∀ s : ℝ,
      (∫ x, (∑ i, ∑ j ∈ T, l.discrepancy (D j) (indicatorWave label i (b i-a i)) s x)/2 ∂m)^2 ≤
        T.card * K * exp (-s) := by
  choose K hp he using l.uniform_label part cuts
  refine ⟨(Fintype.card I:ℝ)*(∑ i, K i)/4,
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => hp i)) (by norm_num),?_⟩
  intro κ T D hD hd s
  let f := fun i x => ∑ j ∈ T, l.discrepancy (D j) (indicatorWave label i (b i-a i)) s x
  have hu (i : I) := he i T D hD hd s
  rw [integral_div,integral_finsetSum _ (fun i _ => (hu i).1),div_pow]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ∫ x, f i x ∂m)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] at hc
  have hb := hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum
    (fun i _ => (hu i).2)) (Nat.cast_nonneg _))
  rw [← sum_mul,← mul_sum] at hb
  exact (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 2^2)).trans_eq (by ring)

end Irregular.BandLaw
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.BandLaw
open scoped Classical

variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
    {I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [StandardBorelSpace I] (p : Measure I) [IsProbabilityMeasure p]
    {a b : I → ℝ} {label : ℝ → I}

include l in
/-- A single measurable step for every incoming multiplier. The two actual
scale marginals are exact and the second is independent of its new label.
The error estimate averages over the previous fresh multiplier. -/
theorem phase_coupling (part : LabelPartition univ a b label)
    (cuts : ∀ i ∈ (univ : Finset I), 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (hl : Measurable label) (hp : ∀ i, p.real {i} = b i-a i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
      (bin : ℝ → κ), Measurable bin →
      ∃ K : Kernel ℝ (ℝ × ℝ × I), IsMarkovKernel K ∧
        (∀ w : ℝ, (K w).map Prod.fst = m ∧ (K w).map Prod.snd = m.prod p) ∧
        ∀ s : ℝ, (∫ x, (K (exp s*x)).real (FinitePair.wrong bin label (exp s*x)) ∂m)^2 ≤
          (Fintype.card κ : ℝ) * C * exp (-s) := by
  obtain ⟨C,hC,h⟩ := l.joint_error part cuts
  refine ⟨C,hC,?_⟩
  intro κ _ _ _ bin hb
  obtain ⟨K,hK,he⟩ := FinitePair.step m p bin label hb hl
  refine ⟨K,hK,fun w => ⟨(he w).1,(he w).2.1⟩,fun s => ?_⟩
  let D := fun j => {t | bin t = j}
  have hD (j : κ) : MeasurableSet (D j) := hb (measurableSet_singleton _)
  have hd : Set.PairwiseDisjoint (↑(univ : Finset κ)) D := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => hij ((Eq.symm h₁).trans h₂)
  have ht := h univ D (fun j _ => hD j) hd s
  rw [card_univ] at ht
  refine le_trans (le_of_eq ?_) ht
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [(he (exp s*x)).2.2]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hp i,l.discrepancy_eq hl i _ s x (hD j)]
  rfl

end Irregular.BandLaw
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.FinitePair

variable {I κ : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {bin : ℝ → κ} {label : ℝ → I}
    (K : Kernel ℝ (ℝ × ℝ × I)) [IsMarkovKernel K]

theorem wrong_measurable (hb : Measurable bin) (hl : Measurable label) :
    MeasurableSet {z : ℝ × (ℝ × ℝ × I) | z.2 ∈ wrong bin label z.1} := by
  have hmono : Monotone (fun x : ℝ => (⌊x⌋:ℝ)) :=
    fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)
  have hfract : Measurable (Int.fract : ℝ → ℝ) := measurable_id.sub hmono.measurable
  let f := fun z : ℝ × (ℝ × ℝ × I) => (bin z.2.1,label (Int.fract (z.1*z.2.1)))
  let g := fun z : ℝ × (ℝ × ℝ × I) => (bin z.2.2.1,z.2.2.2)
  have hf : Measurable f := (hb.comp (measurable_fst.comp measurable_snd)).prodMk
    (hl.comp (hfract.comp (measurable_fst.mul (measurable_fst.comp measurable_snd))))
  have hg : Measurable g := by unfold g; fun_prop
  exact (measurableSet_eq_fun hf hg).compl

def failure (bin : ℝ → κ) (label : ℝ → I) (w : ℝ) := (K w).real (wrong bin label w)

theorem failure_measurable (hb : Measurable bin) (hl : Measurable label) :
    Measurable (failure K bin label) :=
  (Kernel.measurable_kernel_prodMk_left (κ:=K) (wrong_measurable hb hl)).ennreal_toReal

theorem failure_integrable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (hb : Measurable bin) (hl : Measurable label) {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun ω => failure K bin label (f ω)) ν := by
  refine (integrable_const (1:ℝ)).mono'
    ((failure_measurable K hb hl).comp hf).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (show 0 ≤ failure K bin label (f ω) from measureReal_nonneg)]
  exact measureReal_le_one

theorem averaged (m ν : Measure ℝ) [IsProbabilityMeasure m] [IsProbabilityMeasure ν]
    (hb : Measurable bin) (hl : Measurable label) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ s : ℝ, (∫ x, failure K bin label (exp s*x) ∂m)^2 ≤ C * exp (-s)) (r : ℝ) :
    (∫ z, failure K bin label (exp z.1*z.2) ∂ν.prod m) ≤
      ν.real (Set.Iio r) + √C * exp (-r/2) := by
  have hi := failure_integrable K (ν.prod m) hb hl
    (show Measurable (fun z : ℝ × ℝ => exp z.1 * z.2) by fun_prop)
  rw [integral_prod _ hi]
  let B := √C * exp (-r/2)
  have h₀ : 0 ≤ B := by unfold B; positivity
  have hu := (integrable_const (μ:=ν) (1:ℝ)).indicator (measurableSet_Iio (a:=r))
  apply le_trans (integral_mono hi.integral_prod_left (hu.add (integrable_const B)) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add hu (integrable_const B),integral_indicator measurableSet_Iio,
      setIntegral_const,smul_eq_mul,mul_one,integral_const,probReal_univ,one_smul]
  intro s
  change (∫ x, failure K bin label (exp s*x) ∂m) ≤ (Set.Iio r).indicator (fun _ => (1:ℝ)) s + B
  by_cases h : s ∈ Set.Iio r
  · rw [Set.indicator_of_mem h]
    have h₁ := failure_integrable K m hb hl (show Measurable (fun x : ℝ => exp s*x) by fun_prop)
    have h₂ := integral_mono h₁ (integrable_const (1:ℝ)) (fun _ => measureReal_le_one)
    rw [integral_const,probReal_univ,one_smul] at h₂
    exact h₂.trans (le_add_of_nonneg_right h₀)
  rw [Set.indicator_of_notMem h,zero_add]
  have h₂ : C * exp (-s) ≤ B^2 := by
    rw [show B^2 = C * exp (-r) by
      unfold B
      rw [mul_pow,Real.sq_sqrt hC,sq,← exp_add]; ring_nf]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (le_of_not_gt h))) hC
  exact le_of_sq_le_sq ((hs s).trans h₂) h₀

end Irregular.FinitePair
end
end

section
open MeasureTheory Real Finset ProbabilityTheory Filter
noncomputable section
namespace Irregular.FinitePair
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem growth_series {Y : ℕ → Ω → ℝ} {χ a b : ℝ} (hab : a < b) (hχ : 0 < χ)
    (hi : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc a b)
    (he : ∀ i, (∫ ω, Y i ω ∂μ) = χ) (w : Ω → ℝ) {R : ℝ}
    (hw : ∀ᵐ ω ∂μ, -R ≤ w ω) (ν : ℕ → Measure ℝ)
    (hlaw : ∀ j : ℕ, MeasurePreserving (fun ω => w ω + ∑ i ∈ range j, Y i ω) μ (ν j)) :
    Summable fun j : ℕ => (ν j).real (Set.Iio (χ/2*j)) := by
  obtain ⟨D,hD,h⟩ := bounded_absolute_tail hab hi hm hb he
  let c := χ^2/(16*D)
  have hc : 0 < c := by unfold c; positivity
  have hg := (summable_geometric_of_lt_one (exp_pos (-c)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hc))).mul_left (2:ℝ)
  obtain ⟨N,hN⟩ := exists_nat_gt (4*R/χ)
  apply hg.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with j hj hj'
  have hj₀ : 0 < (j:ℝ) := by exact_mod_cast hj'
  rw [Real.norm_of_nonneg measureReal_nonneg,← exp_nat_mul]
  have hR := (div_lt_iff₀ hχ).mp (hN.trans_le (Nat.cast_le.mpr hj))
  have ht := h (range j) j hj₀ (by rw [card_range];linarith) (χ*j/4) (by positivity)
  have hbound : -( (χ*(j:ℝ)/4)^2)/(D*j) = j * (-c) := by
    unfold c
    field_simp
    ring
  rw [hbound] at ht
  apply le_trans _ ht
  have hν := (hlaw j).map_eq
  rw [Measure.real,← hν,Measure.map_apply (hlaw j).measurable measurableSet_Iio]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hw] with ω hw' hx
  change w ω + ∑ i ∈ range j, Y i ω < χ/2*j at hx
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

end Irregular.FinitePair
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.BandLaw
open scoped Classical

variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
    {I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [StandardBorelSpace I] (p : Measure I) [IsProbabilityMeasure p]
    {a b : I → ℝ} {label : ℝ → I}

open FinitePair
include l in
theorem summable_steps (part : LabelPartition univ a b label)
    (cuts : ∀ i ∈ (univ : Finset I), 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (hl : Measurable label) (hp : ∀ i, p.real {i} = b i-a i)
    {κ : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)]
    (bin : ∀ j, ℝ → κ j) (hb : ∀ j, Measurable (bin j))
    {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ j, (Fintype.card (κ j) : ℝ) ≤ B*((j:ℝ)+1)^2)
    (ν : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    {c : ℝ} (hc : 0 < c) (hν : Summable fun j : ℕ => (ν j).real (Set.Iio (c*j))) :
    ∃ K : ℕ → Kernel ℝ (ℝ × ℝ × I), (∀ j, IsMarkovKernel (K j)) ∧
      (∀ j w, (K j w).map Prod.fst = m ∧ (K j w).map Prod.snd = m.prod p) ∧
      Summable (fun j => ∫ z, failure (K j) (bin j) label (exp z.1*z.2) ∂(ν j).prod m) := by
  obtain ⟨C,hC,h⟩ := l.phase_coupling p part cuts hl hp
  choose K hK hm he using fun j => h (bin j) (hb j)
  refine ⟨K,hK,hm,?_⟩
  have hr : exp (-(c/2)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖exp (-(c/2))‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos (exp_pos _)])
  simp only [pow_one] at hs
  have hd := (hs.add (summable_geometric_of_lt_one (exp_pos _).le hr)).mul_left (√(B*C))
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => measureReal_nonneg)
    (fun j => ?_) (hν.add hd)
  have hu := averaged (K j) m (ν j) (hb j) hl (mul_nonneg (Nat.cast_nonneg _) hC)
    (he j) (c*j)
  apply hu.trans
  apply add_le_add le_rfl
  have hx : √((Fintype.card (κ j):ℝ)*C) ≤ √(B*C)*((j:ℝ)+1) := by
    have h₁ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hn j) hC)
    rw [mul_right_comm B,Real.sqrt_mul (mul_nonneg hB hC),Real.sqrt_sq (by positivity)] at h₁
    exact h₁
  apply (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans_eq
  rw [← exp_nat_mul,show -(c*(j:ℝ))/2 = (j:ℝ)* (-(c/2)) by ring]
  ring

end Irregular.BandLaw
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.BandLaw
open scoped Classical

variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
    {I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [StandardBorelSpace I] (p : Measure I) [IsProbabilityMeasure p]
    {a b : I → ℝ} {label : ℝ → I}

open FinitePair
include l in
theorem steps_of_drift (part : LabelPartition univ a b label)
    (cuts : ∀ i ∈ (univ : Finset I), 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (hl : Measurable label) (hp : ∀ i, p.real {i} = b i-a i)
    {κ : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)]
    (bin : ∀ j, ℝ → κ j) (hb : ∀ j, Measurable (bin j))
    {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ j, (Fintype.card (κ j) : ℝ) ≤ B*((j:ℝ)+1)^2)
    (ν : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} {χ u v : ℝ} (huv : u < v) (hχ : 0 < χ)
    (hi : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (hy : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc u v)
    (he : ∀ i, (∫ ω, Y i ω ∂μ) = χ) (w : Ω → ℝ) {R : ℝ}
    (hw : ∀ᵐ ω ∂μ, -R ≤ w ω)
    (hlaw : ∀ j : ℕ, MeasurePreserving (fun ω => w ω + ∑ i ∈ range j, Y i ω) μ (ν j)) :
    ∃ K : ℕ → Kernel ℝ (ℝ × ℝ × I), (∀ j, IsMarkovKernel (K j)) ∧
      (∀ j w, (K j w).map Prod.fst = m ∧ (K j w).map Prod.snd = m.prod p) ∧
      Summable (fun j => ∫ z, failure (K j) (bin j) label (exp z.1*z.2) ∂(ν j).prod m) := by
  exact l.summable_steps p part cuts hl hp bin hb hB hn ν (half_pos hχ)
    (growth_series huv hχ hi hm hy he w hw ν hlaw)

end Irregular.BandLaw
end
end

section
open MeasureTheory ProbabilityTheory Finset Preorder
noncomputable section
namespace Irregular.SequenceLaw
variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (K : ∀ n : ℕ, Kernel (↥(Iic n) → Z) Z) [∀ n, IsMarkovKernel (K n)]

def law : Measure (ℕ → Z) := Kernel.trajMeasure (X:=fun _ => Z) μ K
instance law_prob : IsProbabilityMeasure (law μ K) := by unfold law;infer_instance

def pre (n : ℕ) (x : ℕ → Z) (i : ↥(Iic n)) := x i
theorem pre_measurable (n : ℕ) : Measurable (pre (Z:=Z) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem split (n : ℕ) :
    (law μ K).map (pre n) ⊗ₘ K n =
      (law μ K).map (fun x => (pre n x,x (n+1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X:=fun _ => Z) (μ₀:=μ) (κ:=K) (a:=n)

omit [IsProbabilityMeasure μ] in
theorem initial : (law μ K).map (fun x => x 0) = μ := by
  have h : (law μ K).map (pre 0) =
      μ.map (MeasurableEquiv.piUnique (fun _ : ↥(Iic (0:ℕ)) => Z)).symm := by
    change (Kernel.trajMeasure (X:=fun _ => Z) μ K).map (frestrictLe 0) = _
    rw [Kernel.trajMeasure,Measure.map_comp _ _ (measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe,Kernel.partialTraj_self]
    simp
  let f := fun x : ↥(Iic (0:ℕ)) → Z => x ⟨0,mem_Iic.mpr le_rfl⟩
  have he := congrArg (fun ρ => Measure.map f ρ) h
  rw [Measure.map_map (measurable_pi_apply _) (pre_measurable _),
    Measure.map_map (measurable_pi_apply _) (MeasurableEquiv.measurable _)] at he
  exact he.trans Measure.map_id

theorem past (n : ℕ) (U : Set (↥(Iic n) → Z)) (hu : MeasurableSet U)
    (V : Set Z) (hv : MeasurableSet V) {p : ENNReal} (hp : ∀ y, K n y V = p) :
    law μ K ((pre n ⁻¹' U) ∩ {x | x (n+1) ∈ V}) = law μ K (pre n ⁻¹' U) * p := by
  have h := congrArg (fun ρ => ρ (U ×ˢ V)) (split μ K n)
  rw [Measure.compProd_apply_prod hu hv,
    Measure.map_apply ((pre_measurable n).prodMk (measurable_pi_apply _)) (hu.prod hv)] at h
  simp only [hp,setLIntegral_const,Measure.map_apply (pre_measurable n) hu] at h
  exact h.symm.trans (mul_comm _ _)

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Finset Preorder
noncomputable section
namespace Irregular.SequenceLaw
variable {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (K : ∀ n : ℕ, Kernel (↥(Iic n) → Z) Z) [∀ n, IsMarkovKernel (K n)]

theorem step_error (n : ℕ) (E : Set ((↥(Iic n) → Z) × Z)) (he : MeasurableSet E) :
    (law μ K).real {x | (pre n x,x (n+1)) ∈ E} =
      ∫ x, (K n (pre n x)).real (Prod.mk (pre n x) ⁻¹' E) ∂law μ K := by
  have h := congrArg (fun ρ : Measure ((↥(Iic n) → Z) × Z) => ρ E) (split μ K n)
  rw [Measure.map_apply ((pre_measurable n).prodMk (measurable_pi_apply _)) he,
    Measure.compProd_apply he] at h
  have hm : Measurable (fun z => K n z (Prod.mk z ⁻¹' E)) := Kernel.measurable_kernel_prodMk_left he
  rw [lintegral_map hm (pre_measurable n)] at h
  exact (congrArg ENNReal.toReal h.symm).trans
    (integral_toReal (hm.comp (pre_measurable n)).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)).symm

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Finset Preorder
noncomputable section
namespace Irregular.SequenceLaw
variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (K : ∀ n : ℕ, Kernel (↥(Iic n) → Z) Z) [∀ n, IsMarkovKernel (K n)]
    (f : ℕ → Z → X) (ν : ℕ → Measure X)

theorem iid_proj (hf : ∀ i, Measurable (f i)) (h₀ : μ.map (f 0) = ν 0)
    (h : ∀ n y, (K n y).map (f (n+1)) = ν (n+1)) :
    (∀ i, MeasurePreserving (fun x : ℕ → Z => f i (x i)) (law μ K) (ν i)) ∧
    iIndepFun (fun i (x : ℕ → Z) => f i (x i)) (law μ K) := by
  have step (n : ℕ) (U : Set (↥(Iic n) → Z)) (hu : MeasurableSet U)
      (V : Set X) (hv : MeasurableSet V) :
      law μ K ((pre n ⁻¹' U) ∩ ((fun x : ℕ → Z => f (n+1) (x (n+1))) ⁻¹' V)) =
        law μ K (pre n ⁻¹' U) * ν (n+1) V := by
    apply past μ K n U hu (f (n+1) ⁻¹' V) (hv.preimage (hf _))
    intro y
    rw [← h n y,Measure.map_apply (hf _) hv]
  have hm (i) : Measurable (fun x : ℕ → Z => f i (x i)) := (hf _).comp (measurable_pi_apply _)
  have hv (i) : MeasurePreserving (fun x : ℕ → Z => f i (x i)) (law μ K) (ν i) := by
    refine ⟨hm i,?_⟩
    cases i with
    | zero =>
      exact (Measure.map_map (hf 0) (measurable_pi_apply 0)).symm.trans
        ((congrArg (fun ρ => ρ.map (f 0)) (initial μ K)).trans h₀)
    | succ n =>
      ext S hs
      rw [Measure.map_apply (hm _) hs]
      simpa using step n Set.univ MeasurableSet.univ S hs
  refine ⟨hv,iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_⟩
  intro S sets hs
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert j S hS ih =>
    have hn : j ∉ S := fun hh => (lt_irrefl j) (hS j hh)
    have hs' (i : ℕ) (hi : i ∈ S) := hs i (mem_insert_of_mem hi)
    have hj := hs j (mem_insert_self _ _)
    rw [prod_insert hn,← ih hs',Finset.set_biInter_insert]
    cases j with
    | zero =>
      have hzero : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
        Nat.not_lt_zero _ (hS i hi)
      simp [hzero]
    | succ n =>
      let U := ⋂ i : ↥(Iic n), ⋂ _ : i.val ∈ S, {x : ↥(Iic n) → Z | f i.val (x i) ∈ sets i.val}
      have hu : MeasurableSet U := MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun hi => (hs' _ hi).preimage ((hf _).comp (measurable_pi_apply i))
      have he : (⋂ i ∈ S, (fun x : ℕ → Z => f i (x i)) ⁻¹' sets i) = pre n ⁻¹' U := by
        ext x
        simp only [Set.mem_iInter,Set.mem_preimage,U,Set.mem_ofPred_eq,pre]
        exact ⟨fun h i hi => h i hi,fun h i hi =>
          h ⟨i,mem_Iic.mpr (Nat.le_of_lt_succ (hS i hi))⟩ hi⟩
      rw [he,Set.inter_comm,mul_comm,step n U hu _ hj,← (hv (n+1)).map_eq,
        Measure.map_apply (hm _) hj]

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Finset Preorder Real
noncomputable section
namespace Irregular.SequenceLaw
variable {I : Type*} [MeasurableSpace I]

abbrev Triple (I : Type*) := ℝ × ℝ × I
abbrev History (I : Type*) (n : ℕ) := ↥(Iic n) → Triple I
abbrev Path (I : Type*) := ℕ → Triple I

def physical (n : ℕ) (x : Path I) := (x n).1
def copy (n : ℕ) (x : Path I) := (x n).2
def position (n : ℕ) (x : Path I) :=
  physical 0 x + ∑ i ∈ range n, log (physical (i+1) x)

def incoming (n : ℕ) (x : History I n) := exp (position n (fun i =>
  if h : i ≤ n then x ⟨i,mem_Iic.mpr h⟩ else x ⟨0,mem_Iic.mpr (Nat.zero_le _)⟩))

theorem physical_m (n : ℕ) : Measurable (physical (I:=I) n) :=
  measurable_fst.comp (measurable_pi_apply n)

theorem position_m (n : ℕ) : Measurable (position (I:=I) n) :=
  (physical_m 0).add (Finset.measurable_fun_sum _ fun i _ => (physical_m (i+1)).log)

theorem incoming_m (n : ℕ) : Measurable (incoming (I:=I) n) := by
  apply Real.measurable_exp.comp
  apply (position_m n).comp
  apply Measurable.of_eval
  intro i
  by_cases hi : i ≤ n
  · simp only [dite_eq_left hi]
    exact measurable_pi_apply _
  simp only [dite_eq_right hi]
  exact measurable_pi_apply _

omit [MeasurableSpace I] in
theorem incoming_path (n : ℕ) (x : Path I) : incoming n (pre n x) = exp (position n x) := by
  unfold incoming position physical
  congr 1
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl ?_)
  · simp [pre]
  intro i hi
  have hi' : i+1 ≤ n := mem_range.mp hi
  simp [hi',pre]

variable (μ₀ m : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure m]
    (p : Measure I) [IsProbabilityMeasure p]
    (K : ℕ → Kernel ℝ (Triple I)) [∀ j, IsMarkovKernel (K j)]

def transitions : (n : ℕ) → Kernel (History I n) (Triple I)
  | 0 => Kernel.const _ (m.prod (m.prod p))
  | j+1 => (K j).comap (incoming (j+1)) (incoming_m _)

instance trans_markov (n : ℕ) : IsMarkovKernel (transitions m p K n) := by
  cases n <;> simp only [transitions] <;> infer_instance

def experiment := law (μ₀.prod (m.prod p)) (transitions m p K)
instance prob : IsProbabilityMeasure (experiment μ₀ m p K) := by unfold experiment;infer_instance

def scaleLaw (n : ℕ) := if n = 0 then μ₀ else m

theorem streams (hm : ∀ j w, (K j w).map Prod.fst = m ∧ (K j w).map Prod.snd = m.prod p) :
    ((∀ i, MeasurePreserving (physical i) (experiment μ₀ m p K) (scaleLaw μ₀ m i)) ∧
      iIndepFun physical (experiment μ₀ m p K)) ∧
    ((∀ i, MeasurePreserving (copy i) (experiment μ₀ m p K) (m.prod p)) ∧
      iIndepFun copy (experiment μ₀ m p K)) := by
  constructor
  · apply iid_proj (μ₀.prod (m.prod p)) (transitions m p K) (fun _ => Prod.fst)
      (scaleLaw μ₀ m) (fun _ => measurable_fst)
    · exact measurePreserving_fst.map_eq
    intro n y
    cases n with
    | zero => exact measurePreserving_fst.map_eq
    | succ j => exact (hm j (incoming (j+1) y)).1
  apply iid_proj (μ₀.prod (m.prod p)) (transitions m p K) (fun _ => Prod.snd)
    (fun _ => m.prod p) (fun _ => measurable_snd)
  · exact measurePreserving_snd.map_eq
  intro n y
  cases n with
  | zero => exact measurePreserving_snd.map_eq
  | succ j => exact (hm j (incoming (j+1) y)).2

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Finset Preorder Real
noncomputable section
namespace Irregular.SequenceLaw
variable {I : Type*} [MeasurableSpace I]

variable (P : Measure (Path I)) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem position_indep (h : iIndepFun physical P) (n : ℕ) :
    IndepFun (position n) (physical (n+1)) P := by
  have hd : Disjoint (Iic n) ({n+1} : Finset ℕ) := by simp
  have hh := h.indepFun_finset _ _ hd (fun i => physical_m i)
  let F := fun z : ↥(Iic n) → ℝ =>
    z ⟨0,mem_Iic.mpr (Nat.zero_le _)⟩ +
    ∑ i ∈ range n, log (if h : i+1 ≤ n then z ⟨i+1,mem_Iic.mpr h⟩ else 0)
  have hf : Measurable F := by
    refine (measurable_pi_apply _).add (Finset.measurable_fun_sum _ fun i hi => ?_)
    have hi' : i+1 ≤ n := mem_range.mp hi
    simp only [dite_eq_left hi']
    exact (measurable_pi_apply _).log
  let g := fun z : ↥({n+1} : Finset ℕ) → ℝ => z ⟨n+1,mem_singleton_self _⟩
  have h' := hh.comp hf (show Measurable g from measurable_pi_apply _)
  have he : F ∘ (fun x : Path I => fun i : ↥(Iic n) => physical i x) = position n := by
    funext x
    unfold F position
    simp only [Function.comp_apply]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl ?_)
    intro i hi
    rw [dite_eq_left (show i+1 ≤ n from mem_range.mp hi)]
  rw [he] at h'
  exact h'

theorem position_joint (h : iIndepFun physical P) (m : Measure ℝ) (n : ℕ)
    (hm : MeasurePreserving (physical (n+1)) P m) :
    MeasurePreserving (fun x => (position n x,physical (n+1) x))
      P ((P.map (position n)).prod m) := by
  refine ⟨(position_m n).prodMk (physical_m _),?_⟩
  rw [(position_indep P h n).map_prod_eq_prod_map_map (position_m n).aemeasurable
    (physical_m _).aemeasurable,hm.map_eq]

omit [MeasurableSpace I] in
theorem next_position (n : ℕ) (x : Path I) (hx : 0 < physical (n+1) x) :
    exp (position (n+1) x) = exp (position n x) * physical (n+1) x := by
  rw [position,position,sum_range_succ,← add_assoc,exp_add,exp_log hx]

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Finset Preorder Real
noncomputable section
namespace Irregular.SequenceLaw
variable {I : Type*} [MeasurableSpace I]

open FinitePair
variable [Fintype I] [MeasurableSingletonClass I]
    (μ₀ m : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure m]
    (p : Measure I) [IsProbabilityMeasure p]
    (K : ℕ → Kernel ℝ (Triple I)) [∀ j, IsMarkovKernel (K j)]

def miss {κ : Type*} (bin : ℝ → κ) (label : ℝ → I) (j : ℕ) :=
  {x : Path I | x (j+2) ∈ wrong bin label (exp (position (j+1) x))}

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {bin : ℝ → κ} {label : ℝ → I}

theorem realize_error (hb : Measurable bin) (hl : Measurable label) (j : ℕ) :
    (experiment μ₀ m p K).real (miss bin label j) =
      ∫ x, failure (K j) bin label (exp (position (j+1) x)) ∂experiment μ₀ m p K := by
  let E := {z : History I (j+1) × Triple I | z.2 ∈ wrong bin label (incoming (j+1) z.1)}
  have he : MeasurableSet E := (wrong_measurable hb hl).preimage
    (((incoming_m (j+1)).comp measurable_fst).prodMk measurable_snd)
  have h := step_error (μ₀.prod (m.prod p)) (transitions m p K) (j+1) E he
  have ht : {x : Path I | (pre (j+1) x,x (j+1+1)) ∈ E} = miss bin label j := by
    ext x
    change x (j+2) ∈ wrong bin label (incoming (j+1) (pre (j+1) x)) ↔ _
    rw [incoming_path]
    rfl
  rw [ht] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards with x
  change failure (K j) bin label (incoming (j+1) (pre (j+1) x)) = _
  rw [incoming_path]

theorem error_identity (hm : ∀ n w, (K n w).map Prod.fst = m ∧ (K n w).map Prod.snd = m.prod p)
    (hp : ∀ᵐ x ∂m, 0 < x) (hb : Measurable bin) (hl : Measurable label) (j : ℕ) :
    (experiment μ₀ m p K).real (miss bin label j) =
      ∫ z, failure (K j) bin label (exp z.1*z.2)
        ∂((experiment μ₀ m p K).map (position j)).prod m := by
  let P := experiment μ₀ m p K
  obtain ⟨⟨hh,hi⟩,_⟩ := streams μ₀ m p K hm
  have hs : MeasurePreserving (physical (j+1)) P m := hh _
  have hj := position_joint P hi m j hs
  have hw : Measurable (fun z : ℝ × ℝ => failure (K j) bin label (exp z.1*z.2)) :=
    (failure_measurable _ hb hl).comp (by fun_prop)
  rw [realize_error μ₀ m p K hb hl j]
  refine Eq.trans ?_ ((integral_map hj.measurable.aemeasurable hw.aestronglyMeasurable).symm.trans
    (congrArg (fun ρ => ∫ z, failure (K j) bin label (exp z.1*z.2) ∂ρ) hj.map_eq))
  apply integral_congr_ae
  filter_upwards [hs.quasiMeasurePreserving.ae hp] with x hx
  rw [next_position j x hx]

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Finset Preorder Real
noncomputable section
namespace Irregular.SequenceLaw
variable {I : Type*} [MeasurableSpace I]

variable (μ₀ m : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure m]
    (P : Measure (Path I)) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure μ₀] [IsProbabilityMeasure m] in
theorem transient (l : BandLaw m) (hχ : 0 < ∫ t, log t ∂m)
    {R : ℝ} (hw : ∀ᵐ w ∂μ₀, -R ≤ w)
    (hm : ∀ i, MeasurePreserving (physical i) P (scaleLaw μ₀ m i))
    (hi : iIndepFun physical P) :
    Summable fun j : ℕ => (P.map (position j)).real
      (Set.Iio (((∫ t, log t ∂m)/2)*j)) := by
  let Y := fun i (x : Path I) => log (physical (i+1) x)
  have hy : iIndepFun Y P :=
    (hi.precomp (show Function.Injective Nat.succ from Nat.succ_injective)).comp
      (fun _ => Real.log) (fun _ => Real.measurable_log)
  have hv (i) : MeasurePreserving (physical (i+1)) P m := hm _
  have he (i) : (∫ x, Y i x ∂P) = ∫ t, log t ∂m := by
    have h := integral_map (μ:=P) (hv i).measurable.aemeasurable
      Real.measurable_log.aestronglyMeasurable
    rw [(hv i).map_eq] at h
    exact h.symm
  have h₀ : MeasurePreserving (physical 0) P μ₀ := hm 0
  refine FinitePair.growth_series (show -l.H-1 < l.H by linarith [l.H_nonneg]) hχ hy
    (fun i => (physical_m (i+1)).log) ?_ he (physical 0) (h₀.quasiMeasurePreserving.ae hw) _
    (fun i => ⟨position_m i,rfl⟩)
  intro i
  filter_upwards [(hv i).quasiMeasurePreserving.ae l.positive] with x h
  exact ⟨(sub_le_self _ zero_le_one).trans (abs_le.mp h.2).1,(abs_le.mp h.2).2⟩

end Irregular.SequenceLaw
end
end

section
open MeasureTheory Real Finset
noncomputable section
namespace Irregular.BandLaw
variable {m : Measure ℝ} (l : BandLaw m)

def count (j : ℕ) := ⌊2*l.H*((j:ℝ)+2)^2⌋₊ + 1

def code (j : ℕ) (x : ℝ) : Fin (l.count j) :=
  ⟨min ⌊(log x+l.H)*((j:ℝ)+2)^2⌋₊ ⌊2*l.H*((j:ℝ)+2)^2⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem code_m (j : ℕ) : Measurable (l.code j) := by
  have hu : Measurable (fun x => ⌊(log x+l.H)*((j:ℝ)+2)^2⌋₊) :=
    (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h => Nat.floor_mono h).measurable.comp
      ((Real.measurable_log.add_const _).mul_const _)
  let f := fun n : ℕ => (⟨min n ⌊2*l.H*((j:ℝ)+2)^2⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩ :
    Fin (l.count j))
  exact (measurable_of_countable f).comp hu

theorem count_bound (j : ℕ) :
    (Fintype.card (Fin (l.count j)) : ℝ) ≤ (8*l.H+1)*((j:ℝ)+1)^2 := by
  rw [Fintype.card_fin,count,Nat.cast_add,Nat.cast_one]
  have h := l.H_nonneg
  have hh : ((j:ℝ)+2)^2 ≤ 4*((j:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*l.H by positivity)
  apply (add_le_add_left (Nat.floor_le (show 0 ≤ 2*l.H*((j:ℝ)+2)^2 by positivity)) 1).trans
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]

theorem precise (j : ℕ) {x y : ℝ} (hx : |log x| ≤ l.H) (hy : |log y| ≤ l.H)
    (he : l.code j x = l.code j y) :
    |log x-log y| ≤ 1/((j:ℝ)+2)^2 := by
  let d := ((j:ℝ)+2)^2
  have hd : 0 < d := by unfold d;positivity
  have h (t : ℝ) (ht : |log t| ≤ l.H) :
      ((l.code j t).val:ℝ) ≤ (log t+l.H)*d ∧
      (log t+l.H)*d < ((l.code j t).val:ℝ)+1 := by
    obtain ⟨hu,hv⟩ := abs_le.mp ht
    have h' := Nat.floor_mono (mul_le_mul_of_nonneg_right
      (show log t+l.H ≤ 2*l.H by linarith) hd.le)
    change ((min ⌊(log t+l.H)*d⌋₊ ⌊2*l.H*d⌋₊ : ℕ) : ℝ) ≤ _ ∧
      _ < ((min ⌊(log t+l.H)*d⌋₊ ⌊2*l.H*d⌋₊ : ℕ) : ℝ) + 1
    rw [min_eq_left h']
    exact ⟨Nat.floor_le (mul_nonneg (by linarith) hd.le),Nat.lt_floor_add_one _⟩
  have h₁ := h x hx
  rw [he] at h₁
  have h₂ := h y hy
  refine (le_div_iff₀ hd).mpr ?_
  rw [← abs_of_pos hd,← abs_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Irregular.BandLaw
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.BandLaw
open scoped Classical

variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
    {I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [StandardBorelSpace I] (p : Measure I) [IsProbabilityMeasure p]
    {a b : I → ℝ} {label : ℝ → I}

open FinitePair SequenceLaw
include l in
theorem path_coupling (part : LabelPartition univ a b label)
    (cuts : ∀ i ∈ (univ : Finset I), 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (hl : Measurable label) (hp : ∀ i, p.real {i} = b i-a i)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] {R : ℝ} (hw : ∀ᵐ w ∂μ₀, -R ≤ w)
    (hχ : 0 < ∫ t, log t ∂m)
    {κ : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)]
    (bin : ∀ j, ℝ → κ j) (hb : ∀ j, Measurable (bin j))
    {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ j, (Fintype.card (κ j) : ℝ) ≤ B*((j:ℝ)+1)^2)
    : ∃ P : Measure (Path I), IsProbabilityMeasure P ∧
      (∀ i, MeasurePreserving (physical i) P (scaleLaw μ₀ m i)) ∧ iIndepFun physical P ∧
      (∀ i, MeasurePreserving (copy i) P (m.prod p)) ∧ iIndepFun copy P ∧
      Summable (fun j => P.real (miss (bin j) label j)) := by
  obtain ⟨C,hC,h⟩ := l.phase_coupling p part cuts hl hp
  choose K hK hm he using fun j => h (bin j) (hb j)
  let P := experiment μ₀ m p K
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := streams μ₀ m p K hm
  refine ⟨P,inferInstance,h₁,h₂,h₃,h₄,?_⟩
  let ν := fun j => P.map (position j)
  have hv (j) : IsProbabilityMeasure (ν j) :=
    ⟨by unfold ν;rw [Measure.map_apply (position_m _) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let c := (∫ t, log t ∂m)/2
  have hc : 0 < c := half_pos hχ
  have hν : Summable fun j : ℕ => (ν j).real (Set.Iio (c*j)) :=
    transient μ₀ m P l hχ hw h₁ h₂
  have hpos : ∀ᵐ x ∂m, 0 < x := l.positive.mono fun _ hx => hx.1
  have hx (j : ℕ) : P.real (miss (bin j) label j) =
      ∫ z, failure (K j) (bin j) label (exp z.1*z.2) ∂(ν j).prod m :=
    error_identity μ₀ m p K hm hpos (hb j) hl j
  simp_rw [hx]
  have hr : exp (-(c/2)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖exp (-(c/2))‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos (exp_pos _)])
  simp only [pow_one] at hs
  have hd := (hs.add (summable_geometric_of_lt_one (exp_pos _).le hr)).mul_left (√(B*C))
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => measureReal_nonneg)
    (fun j => ?_) (hν.add hd)
  have hu := averaged (K j) m (ν j) (hb j) hl (mul_nonneg (Nat.cast_nonneg _) hC)
    (he j) (c*j)
  apply hu.trans
  apply add_le_add le_rfl
  have hx : √((Fintype.card (κ j):ℝ)*C) ≤ √(B*C)*((j:ℝ)+1) := by
    have h₁ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hn j) hC)
    rw [mul_right_comm B,Real.sqrt_mul (mul_nonneg hB hC),Real.sqrt_sq (by positivity)] at h₁
    exact h₁
  apply (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans_eq
  rw [← exp_nat_mul,show -(c*(j:ℝ))/2 = (j:ℝ)* (-(c/2)) by ring]
  ring

end Irregular.BandLaw
end
end

section
open MeasureTheory ProbabilityTheory Finset Preorder Real
noncomputable section
namespace Irregular.SequenceLaw
variable {I : Type*} [MeasurableSpace I]

def phase (x : Path I) (j : ℕ) :=
  exp (physical 0 x) * ∏ i ∈ Icc 1 j, physical i x

omit [MeasurableSpace I] in
theorem phase_path (x : Path I) (hx : ∀ i : ℕ, 0 < physical (i+1) x) (j : ℕ) :
    exp (position j x) = phase x j := by
  induction j with
  | zero => simp [phase,position]
  | succ j h =>
    rw [next_position j x (hx j),h,phase,phase,prod_Icc_succ_top (Nat.succ_pos j),mul_assoc]

def bad (label : ℝ → I) (j : ℕ) :=
  {x : Path I | ¬ (label (Int.fract (phase x j)) = (copy j x).2 ∧
    |log (physical j x)-log (copy j x).1| ≤ 1/(j:ℝ)^2)}

variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)

include l in
omit [IsProbabilityMeasure m] in
theorem bad_sum (label : ℝ → I) (P : Measure (Path I)) [IsProbabilityMeasure P]
    (hp : ∀ i, MeasurePreserving (physical (i+1)) P m)
    (hq : ∀ i, MeasurePreserving (fun x => (copy i x).1) P m)
    (hs : Summable (fun j => P.real (miss (l.code j) label j))) :
    Summable (fun j => P.real (bad label j)) := by
  rw [← summable_nat_add_iff 2]
  apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) _ hs
  intro j
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have h (i) := (hp i).quasiMeasurePreserving.ae l.positive
  filter_upwards [ae_all_iff.mpr h,(hq (j+2)).quasiMeasurePreserving.ae l.positive] with x hx hy hb
  intro hm
  apply hb
  change (l.code j (physical (j+2) x),
      label (Int.fract (exp (position (j+1) x)*physical (j+2) x))) =
    (l.code j (copy (j+2) x).1,(copy (j+2) x).2) at hm
  rw [phase_path x (fun i => (hx i).1),phase] at hm
  obtain ⟨he,hf⟩ := Prod.mk.inj hm
  constructor
  · rw [phase,prod_Icc_succ_top (Nat.succ_pos (j+1)),← mul_assoc]
    exact hf
  simpa only [Nat.cast_add,Nat.cast_ofNat] using l.precise j (hx (j+1)).2 hy.2 he

end Irregular.SequenceLaw
end
end

section
open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.BandLaw
open scoped Classical

variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
    {I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [StandardBorelSpace I] (p : Measure I) [IsProbabilityMeasure p]
    {a b : I → ℝ} {label : ℝ → I}

open FinitePair SequenceLaw
include l in
theorem copy_stream (part : LabelPartition univ a b label)
    (cuts : ∀ i ∈ (univ : Finset I), 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (hl : Measurable label) (hp : ∀ i, p.real {i} = b i-a i)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] {R : ℝ} (hw : ∀ᵐ w ∂μ₀, -R ≤ w)
    (hχ : 0 < ∫ t, log t ∂m)
    : ∃ P : Measure (Path I), IsProbabilityMeasure P ∧
      (∀ i, MeasurePreserving (physical i) P (scaleLaw μ₀ m i)) ∧ iIndepFun physical P ∧
      (∀ i, MeasurePreserving (copy i) P (m.prod p)) ∧ iIndepFun copy P ∧
      Summable (fun j => P.real (bad label j)) := by
  have hH := l.H_nonneg
  obtain ⟨P,hP,h₁,h₂,h₃,h₄,h₅⟩ := l.path_coupling p part cuts hl hp μ₀ hw hχ
    l.code l.code_m (show 0 ≤ 8*l.H+1 by positivity) l.count_bound
  refine ⟨P,hP,h₁,h₂,h₃,h₄,?_⟩
  exact bad_sum l label P (fun i => h₁ (i+1)) (fun i =>
    (measurePreserving_fst (μ:=m) (ν:=p)).comp (h₃ i)) h₅

end Irregular.BandLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

variable {D F : Type*} [MeasurableSpace D] [MeasurableSpace F]
    (u : ℕ → Measure D) (v : ℕ → Measure F)
    [∀ j, IsProbabilityMeasure (u j)] [∀ j, IsProbabilityMeasure (v j)]

def zipPaths (z : (ℕ → D) × (ℕ → F)) (j : ℕ) := (z.1 j,z.2 j)

set_option maxHeartbeats 800000 in
theorem zip_law : MeasurePreserving zipPaths
    ((Measure.infinitePi u).prod (Measure.infinitePi v))
    (Measure.infinitePi fun j => (u j).prod (v j)) := by
  have hm : Measurable (zipPaths (D:=D) (F:=F)) := by unfold zipPaths; fun_prop
  refine ⟨hm,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  have hs := (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)).preimage hm
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top (fun _ _ => measure_ne_top _ _))).mp
  rw [Measure.prod_apply hs,← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (ae_of_all _ (fun _ => measure_lt_top _ _)),ENNReal.toReal_prod]
  let f := fun i (x : D) => ((v i) (Prod.mk x ⁻¹' t i)).toReal
  have hf (i) : Measurable (f i) := (measurable_measure_prodMk_left (ht i)).ennreal_toReal
  have hind : iIndepFun (fun i : s => fun x : ℕ → D => x i.val) (Measure.infinitePi u) :=
    (iIndepFun_infinitePi (P:=u) (X:=fun _ x => x) (fun _ => measurable_id)).precomp
      Subtype.val_injective
  calc
    _ = ∫ x, ∏ i : s, f i (x i.val) ∂Measure.infinitePi u := by
      apply integral_congr_ae
      filter_upwards with x
      change (Measure.infinitePi v (Set.pi (↑s) (fun j => Prod.mk (x j) ⁻¹' t j))).toReal = _
      rw [Measure.infinitePi_pi v (fun i _ => (ht i).preimage measurable_prodMk_left),
        ENNReal.toReal_prod,← prod_attach]
      rfl
    _ = ∏ i : s, ∫ x, f i (x i.val) ∂Measure.infinitePi u :=
      hind.integral_fun_prod_comp (f:=fun i : s => f i.val)
        (fun i : s => (measurable_pi_apply i.val).aemeasurable)
        (fun i => (hf i).aestronglyMeasurable)
    _ = _ := by
      rw [← prod_attach s (fun i => ((u i).prod (v i) (t i)).toReal)]
      apply prod_congr rfl
      intro i _
      rw [← integral_map (measurable_pi_apply i.val).aemeasurable
        (hf i).aestronglyMeasurable,Measure.infinitePi_map_eval,Measure.prod_apply (ht i)]
      exact integral_toReal (measurable_measure_prodMk_left (ht i)).aemeasurable
        (ae_of_all _ (fun _ => measure_lt_top _ _))

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

variable {D F Ω : Type*} [MeasurableSpace D] [MeasurableSpace F] [MeasurableSpace Ω]
    (u : ℕ → Measure D) (v : ℕ → Measure F)
    [∀ j, IsProbabilityMeasure (u j)] [∀ j, IsProbabilityMeasure (v j)]

theorem split_law : MeasurePreserving (fun x : ℕ → D × F => (fun i => (x i).1,fun i => (x i).2))
    (Measure.infinitePi fun j => (u j).prod (v j))
    ((Measure.infinitePi u).prod (Measure.infinitePi v)) := by
  refine ⟨by fun_prop,?_⟩
  rw [← (zip_law u v).map_eq,Measure.map_map (by fun_prop) (zip_law u v).measurable]
  exact Measure.map_id

omit [∀ j, IsProbabilityMeasure (v j)] in
theorem on_coords {f : ℕ → D → F} (hf : ∀ j, MeasurePreserving (f j) (u j) (v j)) :
    MeasurePreserving (fun x i => f i (x i)) (Measure.infinitePi u) (Measure.infinitePi v) := by
  refine ⟨Measurable.of_eval (fun i => (hf i).measurable.comp (measurable_pi_apply i)),?_⟩
  rw [Measure.infinitePi_map_pi u (fun i => (hf i).measurable)]
  congrm Measure.infinitePi fun i => ?_
  exact (hf i).map_eq

omit [∀ j, IsProbabilityMeasure (u j)] in
theorem joint_law {P : Measure Ω} {X : ℕ → Ω → D}
    (hx : ∀ j, MeasurePreserving (X j) P (u j)) (hi : iIndepFun X P) :
    MeasurePreserving (fun x j => X j x) P (Measure.infinitePi u) := by
  refine ⟨Measurable.of_eval (fun i => (hx i).measurable),?_⟩
  rw [hi.map_fun_eq_infinitePi_map (fun i => (hx i).measurable)]
  congrm Measure.infinitePi fun i => ?_
  exact (hx i).map_eq

variable (μ₀ m : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure m]

instance scale_prob (i : ℕ) : IsProbabilityMeasure (scaleLaw μ₀ m i) := by
  unfold scaleLaw
  split <;> infer_instance

def switchZero (i : ℕ) : ℝ × ℝ → ℝ × ℝ := if i = 0 then Prod.swap else id

theorem switch_law (i : ℕ) : MeasurePreserving (switchZero i)
    ((scaleLaw μ₀ m i).prod (scaleLaw m μ₀ i)) (m.prod μ₀) := by
  by_cases h : i = 0
  · simp only [switchZero,scaleLaw,ite_eq_left h]
    exact Measure.measurePreserving_swap
  simp only [switchZero,scaleLaw,ite_eq_right h]
  exact MeasurePreserving.id _

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

open FilterChain
variable {I : Type*} [MeasurableSpace I]

abbrev Base (I : Type*) := Path I × Scales
def latent (x : Base I) : Scales × ℝ :=
  (fun i => (switchZero i (physical i x.1,x.2 i)).1,physical 0 x.1)

omit [MeasurableSpace I] in
theorem latent_eq (x : Base I) {i : ℕ} (hi : 1 ≤ i) :
    (latent x).1 i = physical i x.1 := by
  simp [latent,switchZero,show i ≠ 0 by omega]

omit [MeasurableSpace I] in
theorem latent_phase (x : Base I) (j : ℕ) :
    productPhase (latent x).1 (latent x).2 j = phase x.1 j := by
  unfold productPhase phase
  exact congrArg (_ * ·) (prod_congr rfl fun _ hi => latent_eq x (mem_Icc.mp hi).1)

variable (μ₀ m : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure m]
    (P : Measure (Path I)) [IsProbabilityMeasure P]

def baseLaw := P.prod (Measure.infinitePi (scaleLaw m μ₀))

instance base_prob : IsProbabilityMeasure (baseLaw μ₀ m P) := by
  unfold baseLaw
  infer_instance

theorem latent_law (hp : ∀ i, MeasurePreserving (physical i) P (scaleLaw μ₀ m i))
    (hi : iIndepFun physical P) :
    MeasurePreserving latent (baseLaw μ₀ m P) ((Measure.infinitePi fun _ : ℕ => m).prod μ₀) := by
  have a := (joint_law _ hp hi).prod (MeasurePreserving.id (Measure.infinitePi (scaleLaw m μ₀)))
  have b := (zip_law _ _).comp a
  have c := (on_coords _ (fun _ => m.prod μ₀) (switch_law μ₀ m)).comp b
  have d := (split_law (fun _ => m) (fun _ => μ₀)).comp c
  have e := ((MeasurePreserving.id _).prod
    (measurePreserving_eval_infinitePi (fun _ => μ₀) 0)).comp d
  exact e

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

variable {I A : Type*} [Fintype I] [MeasurableSpace A]
    (b : Rows I A) [MeasurableSpace I] [MeasurableSingletonClass I]

omit [MeasurableSingletonClass I] in
theorem periodic_m : Measurable (fun t => b.label (Int.fract t)) := by
  have hmono : Monotone (fun x : ℝ => (⌊x⌋:ℝ)) :=
    fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)
  have hm : Measurable (Int.fract : ℝ → ℝ) := measurable_id.sub hmono.measurable
  apply measurable_to_countable
  intro x
  let i := b.label (Int.fract x)
  change MeasurableSet ((fun t => b.label (Int.fract t)) ⁻¹' {i})
  have he : (fun t => b.label (Int.fract t)) ⁻¹' {i} =
      Int.fract ⁻¹' Set.Ico (b.left i) (b.right i) := by
    ext t
    change b.label (Int.fract t) = i ↔ Int.fract t ∈ Set.Ico (b.left i) (b.right i)
    exact eq_comm.trans ((b.partition _ ⟨Int.fract_nonneg t,Int.fract_lt_one t⟩).2 i
      (mem_univ i)).symm
  rw [he]
  exact measurableSet_Ico.preimage hm

def weights := (volume.restrict (Set.Ico (0:ℝ) 1)).map (fun t => b.label (Int.fract t))

instance weights_prob : IsProbabilityMeasure (weights b) := by
  constructor
  rw [weights,Measure.map_apply (periodic_m b) MeasurableSet.univ,Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ico]
  simp

theorem length_law (i : I) : (weights b).real {i} = b.right i - b.left i := by
  have h := b.endpoints i
  have he : ((fun t => b.label (Int.fract t)) ⁻¹' {i}) ∩ Set.Ico (0:ℝ) 1 =
      Set.Ico (b.left i) (b.right i) := by
    ext t
    change (b.label (Int.fract t) = i ∧ t ∈ Set.Ico (0:ℝ) 1) ↔ t ∈ _
    constructor
    · rintro ⟨ht,ht'⟩
      rw [Int.fract_eq_self.mpr ht'] at ht
      exact ((b.partition _ ht').2 i (mem_univ _)).mpr ht.symm
    intro ht
    have ht' : t ∈ Set.Ico (0:ℝ) 1 := ⟨h.1.trans ht.1,ht.2.trans_le h.2.2⟩
    rw [Int.fract_eq_self.mpr ht']
    exact ⟨(((b.partition _ ht').2 i (mem_univ _)).mp ht).symm,ht'⟩
  rw [measureReal_def,weights,Measure.map_apply (periodic_m b) (measurableSet_singleton _),
    Measure.restrict_apply ((measurableSet_singleton _).preimage (periodic_m b)),he,
    Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr h.2.1.le)]

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

open FilterChain
variable {I A : Type*} [Fintype I] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A]
    (b : Rows I A) (O : Set ℕ) (q : ℕ → Measure A) [∀ j, IsProbabilityMeasure (q j)]

abbrev Noise (I A : Type*) := (I → A) × A
def draws (j : ℕ) : Measure (Noise I A) := (Measure.pi b.W).prod (q j)

instance draws_prob (j : ℕ) : IsProbabilityMeasure (draws b q j) := by
  unfold draws
  infer_instance

def select (z : Scales × ℝ) (j : ℕ) (r : Noise I A) : A :=
  if j ∈ O then r.1 (b.label (Int.fract (productPhase z.1 z.2 j))) else r.2

omit [MeasurableSingletonClass A] [Fintype A] in
theorem select_law (z : Scales × ℝ) (j : ℕ) :
    MeasurePreserving (select b O z j) (draws b q j) (b.law O q z j) := by
  unfold select draws
  by_cases h : j ∈ O
  · simp only [Rows.law,ite_eq_left h]
    exact (measurePreserving_eval b.W _).comp (measurePreserving_fst (ν:=q j))
  simp only [Rows.law,ite_eq_right h]
  exact measurePreserving_snd

def emit (x : (Scales × ℝ) × (ℕ → Noise I A)) :=
  (x.1,fun j => select b O x.1 j (x.2 j))

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem emit_m (hl : Measurable (fun t => b.label (Int.fract t))) : Measurable (emit b O) := by
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro j
  by_cases h : j ∈ O
  · simp only [select,ite_eq_left h]
    have h₀ : Measurable (fun z : (Scales × ℝ) × (ℕ → Noise I A) =>
        productPhase z.1.1 z.1.2 j) := by
      unfold productPhase
      apply Measurable.mul (by fun_prop)
      exact Finset.measurable_fun_prod _ (fun i _ => by fun_prop)
    have he : Measurable (fun x : I × (I → A) => x.2 x.1) := measurable_of_countable _
    exact he.comp ((hl.comp h₀).prodMk (show Measurable (fun z : (Scales × ℝ) × (ℕ → Noise I A) => (z.2 j).1) by fun_prop))
  simp only [select,ite_eq_right h]
  fun_prop

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

open FilterChain
variable {I A : Type*} [Fintype I] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A]
    (b : Rows I A) (O : Set ℕ) (q : ℕ → Measure A) [∀ j, IsProbabilityMeasure (q j)]

variable [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ₀ m : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure m]

theorem emit_law (hl : Measurable (fun t => b.label (Int.fract t))) (hq : ∀ j ∈ O, q j = b.ref) :
    MeasurePreserving (emit b O)
      (((Measure.infinitePi fun _ : ℕ => m).prod μ₀).prod (Measure.infinitePi (draws b q)))
      (b.experiment O q (fun _ => m) μ₀ hq) := by
  refine ⟨emit_m b O hl,?_⟩
  ext s hs
  rw [Measure.map_apply (emit_m b O hl) hs,Measure.prod_apply (hs.preimage (emit_m b O hl)),
    Rows.experiment,Measure.compProd_apply hs]
  refine lintegral_congr (fun z => ?_)
  exact (on_coords _ _ (select_law b O q z)).measure_preimage
    (hs.preimage measurable_prodMk_left).nullMeasurableSet


abbrev Sample (I A : Type*) := Base I × (ℕ → Noise I A)
variable (P : Measure (Path I)) [IsProbabilityMeasure P]

def full := (baseLaw μ₀ m P).prod (Measure.infinitePi (draws b q))
instance full_prob : IsProbabilityMeasure (full b q μ₀ m P) := by
  unfold full
  infer_instance

def observed (z : Sample I A) := emit b O (latent z.1,z.2)

theorem observed_law (hl : Measurable (fun t => b.label (Int.fract t))) (hq : ∀ j ∈ O, q j = b.ref)
    (hp : ∀ i, MeasurePreserving (physical i) P (scaleLaw μ₀ m i))
    (hi : iIndepFun physical P) :
    MeasurePreserving (observed b O) (full b q μ₀ m P) (b.experiment O q (fun _ => m) μ₀ hq) :=
  (emit_law b O q μ₀ m hl hq).comp
    ((latent_law μ₀ m P hp hi).prod (MeasurePreserving.id _))

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

open FilterChain
variable {I A : Type*} [Fintype I] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A]
    (b : Rows I A) (O : Set ℕ) (q : ℕ → Measure A) [∀ j, IsProbabilityMeasure (q j)]

variable [MeasurableSpace I] [MeasurableSingletonClass I]
  (m : Measure ℝ) [IsProbabilityMeasure m] (p : Measure I) [IsProbabilityMeasure p]

def info (x : I × (I → A)) :=
  log ((b.W x.1).real {x.2 x.1}/b.ref.real {x.2 x.1})

def infoLaw := (p.prod (Measure.pi b.W)).map (info b)

instance info_prob : IsProbabilityMeasure (infoLaw b p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable (info b)).aemeasurable).mpr inferInstance

instance log_prob : IsProbabilityMeasure (m.map log) :=
  (Measure.isProbabilityMeasure_map_iff measurable_log.aemeasurable).mpr inferInstance

def pairValue (x : (ℝ × I) × Noise I A) : ℝ × ℝ := (log x.1.1,info b (x.1.2,x.2.1))

omit [IsProbabilityMeasure p] in
theorem pair_law (j : ℕ) : MeasurePreserving (pairValue b)
    ((m.prod p).prod (draws b q j)) ((m.map log).prod (infoLaw b p)) := by
  have a : MeasurePreserving log m (m.map log) := ⟨measurable_log,rfl⟩
  have d : MeasurePreserving (info b) (p.prod (Measure.pi b.W)) (infoLaw b p) :=
    ⟨measurable_of_countable _,rfl⟩
  have c := (MeasurePreserving.id p).prod
    (measurePreserving_fst (μ:=Measure.pi b.W) (ν:=q j))
  exact (a.prod (d.comp c)).comp (measurePreserving_prodAssoc m p (draws b q j))

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

open FilterChain
variable {I A : Type*} [Fintype I] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A]
    (b : Rows I A) (O : Set ℕ) (q : ℕ → Measure A) [∀ j, IsProbabilityMeasure (q j)]

variable [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ₀ m : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure m]
    (p : Measure I) [IsProbabilityMeasure p] (P : Measure (Path I)) [IsProbabilityMeasure P]

def U (j : ℕ) (z : Sample I A) := log (copy j z.1.1).1
def L (j : ℕ) (z : Sample I A) := info b ((copy j z.1.1).2,(z.2 j).1)

theorem streams_law (hp : ∀ i, MeasurePreserving (copy i) P (m.prod p))
    (hi : iIndepFun copy P) :
    MeasurePreserving (fun z : Sample I A => (fun j => U j z,fun j => L b j z))
      (full b q μ₀ m P)
      ((Measure.infinitePi fun _ : ℕ => m.map log).prod
       (Measure.infinitePi fun _ : ℕ => infoLaw b p)) := by
  have a := (joint_law (fun _ => m.prod p) hp hi).comp
    (measurePreserving_fst (μ:=P) (ν:=Measure.infinitePi (scaleLaw m μ₀)))
  have c := (zip_law _ _).comp (a.prod (MeasurePreserving.id (Measure.infinitePi (draws b q))))
  have d := (on_coords _ (fun _ => (m.map log).prod (infoLaw b p)) (pair_law b q m p)).comp c
  exact (split_law (fun _ => m.map log) (fun _ => infoLaw b p)).comp d

def exception (j : ℕ) : Set (Sample I A) :=
  (bad b.label j ×ˢ (Set.univ : Set Scales)) ×ˢ Set.univ

omit [Fintype A] [MeasurableSingletonClass A] [MeasurableSingletonClass I] [IsProbabilityMeasure P] in
theorem exception_sum (hs : Summable fun j => P.real (bad b.label j)) :
    Summable fun j => (full b q μ₀ m P).real (exception b j) := by
  simpa only [exception,full,baseLaw,measureReal_prod_prod,probReal_univ,mul_one] using hs

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

open FilterChain
variable {I A : Type*} [Fintype I] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A]
    (b : Rows I A) (O : Set ℕ) (q : ℕ → Measure A) [∀ j, IsProbabilityMeasure (q j)]

variable [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ₀ m : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure m]
    (p : Measure I) [IsProbabilityMeasure p] (P : Measure (Path I)) [IsProbabilityMeasure P]


omit [MeasurableSingletonClass A] [Fintype A] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem agree (j : ℕ) (z : Sample I A) (hz : z ∉ exception b j) :
    b.label (Int.fract (phase z.1.1 j)) = (copy j z.1.1).2 ∧
      |log (physical j z.1.1) - U j z| ≤ 1/(j:ℝ)^2 :=
  Classical.byContradiction fun h => hz ⟨⟨h,Set.mem_univ _⟩,Set.mem_univ _⟩

omit [MeasurableSingletonClass A] [Fintype A] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem agree_U (j : ℕ) (hj : 1 ≤ j) (z : Sample I A) (hz : z ∉ exception b j) :
    |log ((observed b O z).1.1 j) - U j z| ≤ 1/(j:ℝ)^2 := by
  change |log ((latent z.1).1 j) - U j z| ≤ _
  rw [latent_eq _ hj]
  exact (agree b j z hz).2

omit [MeasurableSingletonClass A] [Fintype A] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem agree_L (j : ℕ) (hj : j ∈ O) (z : Sample I A) (hz : z ∉ exception b j) :
    log (b.ratio (productPhase (observed b O z).1.1 (observed b O z).1.2 j)
      ((observed b O z).2 j)) = L b j z := by
  simp only [observed,emit,select,ite_eq_left hj,Rows.ratio,Rows.row,latent_phase,(agree b j z hz).1]
  rfl

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

variable {I A : Type*} [Fintype I] [MeasurableSpace A] (b : Rows I A)
    [MeasurableSpace I] [MeasurableSingletonClass I]

theorem exception_m (j : ℕ) : MeasurableSet (exception b j) := by
  apply MeasurableSet.prod _ MeasurableSet.univ
  apply MeasurableSet.prod _ MeasurableSet.univ
  have h : Measurable (fun x : Path I => phase x j) :=
    (physical_m 0).exp.mul (Finset.measurable_fun_prod _ fun i _ => physical_m i)
  have hc : Measurable (copy (I:=I) j) := measurable_snd.comp (measurable_pi_apply _)
  exact ((measurableSet_eq_fun ((periodic_m b).comp h) hc.snd).inter
    (measurableSet_le ((show Measurable (fun x : ℝ => |x|) from continuous_abs.measurable).comp ((physical_m j).log.sub hc.fst.log)) measurable_const)).compl

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

open FilterChain
variable {I A : Type*} [Fintype I] [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    (b : Rows I A) (O : Set ℕ) (q : ℕ → Measure A) [∀ j, IsProbabilityMeasure (q j)]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] [StandardBorelSpace I]
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] {m : Measure ℝ} [IsProbabilityMeasure m]
    (l : BandLaw m)

set_option maxHeartbeats 800000 in
include l in
theorem output_coupling (hq : ∀ j ∈ O, q j = b.ref)
    {R : ℝ} (hw : ∀ᵐ w ∂μ₀, -R ≤ w) (hχ : 0 < ∫ t, log t ∂m) :
    ∃ Q : Measure (Sample I A), IsProbabilityMeasure Q ∧
      MeasurePreserving (observed b O) Q (b.experiment O q (fun _ => m) μ₀ hq) ∧
      MeasurePreserving (fun z : Sample I A => (fun j => U j z,fun j => L b j z)) Q
        ((Measure.infinitePi fun _ : ℕ => m.map log).prod
         (Measure.infinitePi fun _ : ℕ => infoLaw b (weights b))) ∧
      (∀ j, MeasurableSet (exception b j)) ∧
      Summable (fun j => Q.real (exception b j)) ∧
      (∀ j : ℕ, j ∈ O → ∀ z ∉ exception b j,
        log (b.ratio (productPhase (observed b O z).1.1 (observed b O z).1.2 j)
          ((observed b O z).2 j)) = L b j z) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ z ∉ exception b j,
        |log ((observed b O z).1.1 j) - U j z| ≤ 1/(j:ℝ)^2) := by
  have hpart : LabelPartition univ b.left b.right (fun t => b.label (Int.fract t)) := by
    intro x hx
    simp only [Int.fract_eq_self.mpr hx]
    exact b.partition x hx
  obtain ⟨P,hP,h₁,h₂,h₃,h₄,h₅⟩ := l.copy_stream (weights b) hpart
    (fun i _ => ⟨(b.endpoints i).1,(b.endpoints i).2.1.le,(b.endpoints i).2.2⟩)
    (periodic_m b) (length_law b) μ₀ hw hχ
  have hs : Summable (fun j => P.real (bad b.label j)) := by
    simpa only [bad,Int.fract_fract] using h₅
  exact ⟨full b q μ₀ m P,inferInstance,observed_law b O q μ₀ m P (periodic_m b) hq h₁ h₂,
    streams_law b q μ₀ m (weights b) P h₃ h₄,exception_m b,
    exception_sum b q μ₀ m P hs,agree_L b O,agree_U b O⟩

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

variable {Ω D W : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace W]
  [StandardBorelSpace W] [Nonempty W] {μ : Measure Ω} {ν : Measure D}
  [IsProbabilityMeasure μ] {f : Ω → D}

theorem lift_joint (hf : MeasurePreserving f μ ν)
    {R : Measure (D × W)} [IsProbabilityMeasure R] (hr : MeasurePreserving Prod.fst R ν) :
    ∃ T : Measure (Ω × W), IsProbabilityMeasure T ∧ MeasurePreserving Prod.fst T μ ∧
      MeasurePreserving (fun z => (f z.1,z.2)) T R := by
  let K := R.condKernel.comap f hf.measurable
  have hm : Measurable (fun z : Ω × W => (f z.1,z.2)) :=
    (hf.measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨μ ⊗ₘ K,inferInstance,⟨measurable_fst,Measure.fst_compProd _ _⟩,hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hs.preimage hm)]
  have he : R.fst = μ.map f := hr.map_eq.trans hf.map_eq.symm
  conv_rhs =>
    rw [← R.disintegrate R.condKernel,Measure.compProd_apply hs,he,lintegral_map
      (R.condKernel.measurable_kernel_prodMk_left hs) hf.measurable]
  rfl

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.SequenceLaw
open scoped Classical

variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
  {μ : Measure Ω} {ν : Measure D} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {f : Ω → D} (hf : MeasurePreserving f μ ν)
  {X Y : ℕ → D → ℝ}

omit [IsProbabilityMeasure ν] in
include hf in
theorem pull_iid (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X ν) :
    iIndepFun (fun j => X j ∘ f) μ := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => (hm j).comp hf.measurable)]
  change μ.map ((fun z j => X j z) ∘ f) = _
  rw [← Measure.map_map (Measurable.of_eval hm) hf.measurable,hf.map_eq,
    hi.map_fun_eq_infinitePi_map hm]
  congrm Measure.infinitePi fun j => ?_
  rw [← Measure.map_map (hm j) hf.measurable,hf.map_eq]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
include hf in
theorem pull_mean {g : D → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

def pull_endpoint {O : Set ℕ} {z : ℕ} {m a : ℝ}
    (hf : MeasurePreserving f μ ν) (h : EndpointCoupling ν X Y O z m a) :
    EndpointCoupling μ (fun j => X j ∘ f) (fun j => Y j ∘ f) O z m a where
  low := h.low
  high := h.high
  K := h.K
  width := h.width
  bound := h.bound
  indep := pull_iid hf h.meas h.indep
  meas j := (h.meas j).comp hf.measurable
  bounded j := hf.quasiMeasurePreserving.ae (h.bounded j)
  mean j := (pull_mean hf (h.meas j).aestronglyMeasurable).trans (h.mean j)
  intg l k hk := hf.integrable_comp_of_integrable (h.intg l k hk)
  error l k hk := (pull_mean hf (h.intg l k hk).aestronglyMeasurable).trans_le (h.error l k hk)

end Irregular.SequenceLaw
end
end

section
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
variable {B : Type*} [MeasurableSpace B]
open SequenceLaw

abbrev ScoreSpace := (Scales × Scales) × Scales
def normals (j : ℕ) (x : ScoreSpace) := x.2 j
def scaleScore (j : ℕ) (x : ScoreSpace) := x.1.1 j
def letterScore (j : ℕ) (x : ScoreSpace) := x.1.2 j

variable [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] [StandardBorelSpace I]

set_option maxHeartbeats 1500000 in
theorem score_reduction {r : Resets} (hr : e.r = sparseResets r)
    (hB : 0 ≤ e.B) (hfee : ∀ j, 0 ≤ e.r.g j)
    (hμ : ∀ᵐ u ∂μ₀, u ∈ Set.Icc (-(e.B-e.l.H)) (e.B-e.l.H))
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (R : Measure ScoreSpace) [IsProbabilityMeasure R]
    (hr₁ : MeasurePreserving Prod.fst R
      ((Measure.infinitePi fun _ : ℕ => m.map log).prod
        (Measure.infinitePi fun _ : ℕ => infoLaw e.b (weights e.b))))
    (hr₂ : MeasurePreserving Prod.snd R
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
    (hc : EndpointCoupling R normals letterScore e.O 0 m₀ (√v))
    (hg : EndpointCoupling R normals scaleScore Set.univ 1 χ σ)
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
  have hpos : 0 < ∫ t, log t ∂m := hmean ▸ hγ.trans_lt hχ
  obtain ⟨Q,hQ,hz,hcopy,hem,hs,hL,hU⟩ := output_coupling e.b e.O q μ₀ e.l e.hq
    (R:=e.B-e.l.H) (hμ.mono fun _ h => h.1) hpos
  obtain ⟨T,hT,hfst,hjoint⟩ := lift_joint hcopy hr₁
  have hx := hr₂.comp hjoint
  have hi : iIndepFun (fun j => normals j ∘ (fun z => ((fun j => U j z.1,
      fun j => L e.b j z.1),z.2))) T :=
    pull_iid hx (fun j => measurable_pi_apply j)
      (iIndepFun_infinitePi (X:=fun _ x => x) (fun _ => measurable_id))
  have ha (j : ℕ) := (measurePreserving_eval_infinitePi
    (fun _ : ℕ => gaussianReal 0 1) j).comp hx
  have hs' : Summable (fun j => T.real (Prod.fst ⁻¹' exception e.b j)) := by
    refine hs.congr (fun j => ?_)
    exact congrArg ENNReal.toReal (hfst.measure_preimage (hem j).nullMeasurableSet).symm
  exact e.convergence μ₀ _ hr hB hfee hμ (hz.comp hfst)
    (fun j => (ha j).measurable) hi (fun j => (ha j).hasLaw) m₀ v χ hσ
    (fun j z => L e.b j z.1) (fun j z => U j z.1) (fun j => Prod.fst ⁻¹' exception e.b j)
    hs' (fun j _ hj z hz' => hL j hj z.1 hz') (fun j hj z hz' => hU j hj z.1 hz')
    (pull_endpoint hjoint hc) (pull_endpoint hjoint hg) hγ hM hupper hd hχ hg' hsum ν f hf hside

end RowModel
end Irregular
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.Endpoint
open scoped Classical

abbrev Block := Σ l : ℕ, Fin (pieceCount l)
def left (b : Block) := pieceDate b.1 b.2.val
def right (b : Block) := pieceDate b.1 (b.2.val+1)

theorem geometry (b : Block) :
    2^b.1 ≤ left b ∧ left b < right b ∧ right b ≤ 2^(b.1+1) ∧
      right b - left b = pieceLength b.1 := by
  have hk : b.2.val + 1 ≤ 2^b.1 / pieceLength b.1 := b.2.isLt
  have h := (Nat.mul_le_mul_right (pieceLength b.1) hk).trans
    (Nat.div_mul_le_self _ _)
  have hp := (piece_length_bounds b.1).1
  unfold left right pieceDate
  rw [Nat.add_mul,one_mul,pow_succ]
  rw [Nat.add_mul,one_mul] at h
  omega

theorem apart {b c : Block} (hne : b ≠ c) : right b ≤ left c ∨ right c ≤ left b := by
  obtain ⟨i,k⟩ := b
  obtain ⟨j,r⟩ := c
  rcases lt_trichotomy i j with h|rfl|h
  · exact .inl ((geometry ⟨i,k⟩).2.2.1.trans
      ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (geometry ⟨j,r⟩).1))
  · have hkr : k.val ≠ r.val := fun he => hne (by rw [Fin.ext he])
    unfold left right pieceDate
    simp only
    rcases lt_or_gt_of_ne hkr with h|h
    · exact .inl (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
    · exact .inr (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  · exact .inr ((geometry ⟨j,r⟩).2.2.1.trans
      ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (geometry ⟨i,k⟩).1))

variable (O : Set ℕ)
def lo (b : Block) := observationCount O (left b)
def hi (b : Block) := observationCount O (right b)
def size (b : Block) := hi O b - lo O b

theorem sizes (b : Block) : lo O b ≤ hi O b ∧ size O b ≤ pieceLength b.1 := by
  have h := observationCount_gap O _ _ (geometry b).2.1.le
  rw [(geometry b).2.2.2] at h
  exact h

theorem unique {i : ℕ} {b c : Block} (hb : i ∈ Ico (lo O b) (hi O b))
    (hc : i ∈ Ico (lo O c) (hi O c)) : b = c := by
  by_contra hn
  obtain ⟨hb,hb'⟩ := mem_Ico.mp hb
  obtain ⟨hc,hc'⟩ := mem_Ico.mp hc
  rcases apart hn with h|h
  · exact (not_lt.mpr ((observationCount_mono O h).trans hc)) hb'
  exact (not_lt.mpr ((observationCount_mono O h).trans hb)) hc'

end Irregular.Endpoint
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.Endpoint
open scoped Classical

variable (O : Set ℕ)

abbrev Slot := Option Block × ℕ
def address (i : ℕ) : Slot :=
  if h : ∃ b, i ∈ Ico (lo O b) (hi O b) then
    (some h.choose,i - lo O h.choose) else (none,2*i)

theorem inside (b : Block) (i : ℕ) (h : i ∈ Ico (lo O b) (hi O b)) :
    address O i = (some b,i-lo O b) := by
  have he : ∃ c, i ∈ Ico (lo O c) (hi O c) := ⟨b,h⟩
  rw [address,dite_eq_left he,unique O he.choose_spec h]

def readSlot : Slot → ℕ
  | (none,i) => i/2
  | (some b,i) => lo O b + i

theorem address_inj : Function.Injective (address O) := by
  have inv : Function.LeftInverse (readSlot O) (address O) := by
    intro i
    unfold address
    split
    next h => exact Nat.add_sub_of_le (mem_Ico.mp h.choose_spec).1
    next => simp [readSlot]
  exact inv.injective

theorem spare (i j : ℕ) : address O i ≠ (none,2*j+1) := by
  unfold address
  split
  · simp
  · simp; omega

theorem clock_succ (j : ℕ) :
    observationCount O (j+1) = observationCount O j + if j+1 ∈ O then 1 else 0 := by
  unfold observationCount
  rw [show Icc 1 (j+1) = insert (j+1) (Icc 1 j) by ext i; simp; omega,filter_insert]
  split <;> simp

def letter (j : ℕ) : Slot :=
  if 1 ≤ j ∧ j ∈ O then address O (observationCount O (j-1)) else (none,2*j+1)

theorem letter_inj : Function.Injective (letter O) := by
  have step (i j : ℕ) (hi : 1 ≤ i ∧ i ∈ O) (hij : i < j) :
      observationCount O (i-1) < observationCount O (j-1) := by
    have h := observationCount_mono O (show i ≤ j-1 by omega)
    have he := clock_succ O (i-1)
    rw [Nat.sub_add_cancel hi.1,ite_eq_left hi.2] at he
    omega
  intro i j he
  unfold letter at he
  split at he <;> split at he
  · next hi hj =>
      have eq := address_inj O he
      exact le_antisymm (le_of_not_gt fun h => (step j i hj h).ne eq.symm)
        (le_of_not_gt fun h => (step i j hi h).ne eq)
  · exact (spare O _ _ he).elim
  · exact (spare O _ _ he.symm).elim
  · have := congrArg Prod.snd he
    dsimp at this
    omega

end Irregular.Endpoint
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.Endpoint
open scoped Classical

variable (O : Set ℕ)

theorem clock_sum (x : Slot → ℝ) (m : ℝ) (t : ℕ) :
    centeredLetters (fun j (_ : Unit) => x (letter O j)) O m () t =
    ∑ i ∈ range (observationCount O t), (x (address O i)-m) := by
  induction t with
  | zero => simp [centeredLetters,maskedSum,observationCount]
  | succ t ih =>
    have h := masked_increment (fun j (_ : Unit) => x (letter O j)) O () m
      (Nat.le_succ t)
    rw [show Ioc t (t+1) = {t+1} by ext; simp] at h
    unfold centeredLetters at ih ⊢
    rw [clock_succ]
    rw [clock_succ] at h
    rw [ih,filter_singleton] at h
    by_cases ht : t+1 ∈ O
    · have he : letter O (t+1) = address O (observationCount O t) := by
        rw [letter,ite_eq_left ⟨by omega,ht⟩,Nat.add_sub_cancel]
      rw [ite_eq_left ht,ite_eq_left ht,sum_singleton,he] at h
      rw [ite_eq_left ht,sum_range_succ]
      linarith
    rw [ite_eq_right ht,ite_eq_right ht,sum_empty] at h
    rw [ite_eq_right ht]
    exact sub_eq_zero.mp h

theorem piece_sum (b : Block) (x : Slot → ℝ) :
    (∑ i ∈ range (hi O b), x (address O i)) - ∑ i ∈ range (lo O b), x (address O i) =
    ∑ i ∈ range (size O b), x (some b,i) := by
  have he : hi O b = lo O b + size O b := (Nat.add_sub_of_le (sizes O b).1).symm
  rw [he,sum_range_add,add_sub_cancel_left]
  refine sum_congr rfl fun i hi₀ => ?_
  have hm : lo O b + i ∈ Ico (lo O b) (hi O b) := by
    rw [mem_Ico,he]
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (mem_range.mp hi₀) _⟩
  rw [inside O b _ hm,Nat.add_sub_cancel_left]

end Irregular.Endpoint
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.Endpoint
open scoped Classical

variable (O : Set ℕ)

abbrev Tile := Scales × Scales
abbrev Table := Option Block → Tile

def pick (proj : Tile → Scales) (f : ℕ → Slot) (x : Table) (i : ℕ) :=
  proj (x (f i).1) (f i).2

variable (R : Option Block → Measure Tile) [∀ b, IsProbabilityMeasure (R b)]
    {p : Measure ℝ} [IsProbabilityMeasure p]

theorem iid_pick {proj : Tile → Scales}
    (hp : ∀ b, MeasurePreserving proj (R b) (Measure.infinitePi fun _ : ℕ => p))
    {f : ℕ → Slot} (hf : Function.Injective f) :
    MeasurePreserving (pick proj f) (Measure.infinitePi R) (Measure.infinitePi fun _ : ℕ => p) := by
  have h₁ : MeasurePreserving (fun x b => proj (x b)) (Measure.infinitePi R)
      (Measure.infinitePi fun _ : Option Block => Measure.infinitePi fun _ : ℕ => p) := by
    refine ⟨Measurable.of_eval (fun b => (hp b).measurable.comp (measurable_pi_apply b)),?_⟩
    rw [Measure.infinitePi_map_pi R (f:=fun _ => proj) (fun b => (hp b).measurable)]
    congrm Measure.infinitePi fun b => ?_
    exact (hp b).map_eq
  have h₂ : MeasurePreserving (MeasurableEquiv.curry (Option Block) ℕ ℝ).symm
      (Measure.infinitePi fun _ : Option Block => Measure.infinitePi fun _ : ℕ => p)
      (Measure.infinitePi fun _ : Slot => p) :=
    ⟨by fun_prop,Measure.infinitePi_map_curry_symm (fun _ _ => p)⟩
  have h₃ : MeasurePreserving (fun x i => x (f i)) (Measure.infinitePi fun _ : Slot => p)
      (Measure.infinitePi fun _ : ℕ => p) :=
    ⟨by fun_prop,Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ => p) hf⟩
  exact h₃.comp (h₂.comp h₁)

end Irregular.Endpoint
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.Endpoint
open scoped Classical

variable (O : Set ℕ)


def cost (m a : ℝ) (n : ℕ) (z : Tile) :=
  |(∑ i ∈ range n, (z.1 i - m)) - a * ∑ i ∈ range n, z.2 i|

def scores (x : Table) := pick Prod.fst (letter O) x
def gauss (x : Table) := pick Prod.snd (address O) x

theorem identity (x : Table) (m a : ℝ) (b : Block) :
    |(centeredLetters (fun j (_ : Unit) => scores O x j) O m () (right b) -
      centeredLetters (fun j (_ : Unit) => scores O x j) O m () (left b)) -
      (a * ∑ i ∈ range (hi O b), gauss O x i - a * ∑ i ∈ range (lo O b), gauss O x i)| =
    cost m a (size O b) (x (some b)) := by
  let y := fun s : Slot => (x s.1).1 s.2
  let g := fun s : Slot => (x s.1).2 s.2
  have h (t) : centeredLetters (fun j (_ : Unit) => scores O x j) O m () t =
      ∑ i ∈ range (observationCount O t), (y (address O i)-m) := clock_sum O y m t
  rw [h,h,← mul_sub]
  exact congrArg₂ (fun u v : ℝ => |u - a*v|)
    (piece_sum O b (fun i => y i-m)) (piece_sum O b g)

theorem cost_m (m a : ℝ) (n : ℕ) : Measurable (cost m a n) := by
  unfold cost
  apply (show Measurable (fun x : ℝ => |x|) from continuous_abs.measurable).comp
  exact (Finset.measurable_fun_sum _ (fun _ _ => by fun_prop)).sub
    (measurable_const.mul (Finset.measurable_fun_sum _ (fun _ _ => by fun_prop)))

end Irregular.Endpoint
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.Endpoint
open scoped Classical

variable (O : Set ℕ)

def parity (i : ℕ) : Fin 2 × ℕ := (if i%2=0 then 1 else 0,i/2)

theorem parity_inj : Function.Injective parity := by
  intro i j he
  unfold parity at he
  split at he <;> split at he <;> simp at he <;> omega

def merge (x : Tile) (i : ℕ) :=
  MeasurableEquiv.finTwoArrow.symm x (parity i).1 (parity i).2

theorem merge_even (x : Tile) (i : ℕ) : merge x (2*i) = x.2 i := by
  have h : parity (2*i) = (1,i) := by simp [parity]
  rw [merge,h]
  rfl

theorem merge_odd (x : Tile) (i : ℕ) : merge x (2*i+1) = x.1 i := by
  have h : parity (2*i+1) = (0,i) := by
    unfold parity
    rw [ite_eq_right (by omega),show (2*i+1)/2=i by omega]
  rw [merge,h]
  rfl

def seqLaw (p : Measure ℝ) := Measure.infinitePi fun _ : ℕ => p

instance seq_prob (p : Measure ℝ) [IsProbabilityMeasure p] :
    IsProbabilityMeasure (seqLaw p) := by unfold seqLaw; infer_instance

theorem merge_law (p : Measure ℝ) [IsProbabilityMeasure p] :
    MeasurePreserving merge ((seqLaw p).prod (seqLaw p)) (seqLaw p) := by
  have h₁ : MeasurePreserving MeasurableEquiv.finTwoArrow.symm ((seqLaw p).prod (seqLaw p))
      (Measure.infinitePi fun _ : Fin 2 => seqLaw p) := by
    rw [Measure.infinitePi_eq_pi]
    exact (measurePreserving_finTwoArrow (seqLaw p)).symm _
  have h₂ : MeasurePreserving (MeasurableEquiv.curry (Fin 2) ℕ ℝ).symm
      (Measure.infinitePi fun _ : Fin 2 => seqLaw p)
      (Measure.infinitePi fun _ : Fin 2 × ℕ => p) :=
    ⟨by fun_prop,Measure.infinitePi_map_curry_symm (fun _ _ => p)⟩
  have h₃ : MeasurePreserving (fun x i => x (parity i)) (Measure.infinitePi fun _ : Fin 2 × ℕ => p)
      (seqLaw p) :=
    ⟨by fun_prop,Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ => p) parity_inj⟩
  exact h₃.comp (h₂.comp h₁)

end Irregular.Endpoint
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.Endpoint
open scoped Classical

variable (O : Set ℕ)

abbrev std := gaussianReal 0 1

def budget (K : ℝ) (l : ℕ) := K * ((l:ℝ)+1) * (2:ℝ)^((l:ℝ)*(17/80))

structure Scalar (p : Measure ℝ) (m a : ℝ) where
  low : ℝ
  high : ℝ
  K : ℝ
  width : low < high
  bound : 2 ≤ K
  bounded : ∀ᵐ y ∂p, y ∈ Set.Icc low high
  mean : (∫ y, y ∂p) = m
  one : ∀ l n, n ≤ pieceLength l → ∃ T : Measure Tile, IsProbabilityMeasure T ∧
    MeasurePreserving Prod.fst T (seqLaw p) ∧ MeasurePreserving Prod.snd T (seqLaw std) ∧
    Integrable (cost m a n) T ∧ (∫ x, cost m a n x ∂T) ≤ budget K l

variable {p : Measure ℝ} [IsProbabilityMeasure p] {m a : ℝ}

def length : Option Block → ℕ
  | none => 0
  | some b => size O b

def level : Option Block → ℕ
  | none => 0
  | some b => b.1

theorem make_table (s : Scalar p m a) :
    ∃ T : Measure Table, IsProbabilityMeasure T ∧
      MeasurePreserving (scores O) T (seqLaw p) ∧ MeasurePreserving (gauss O) T (seqLaw std) ∧
      ∀ b : Block, Integrable (fun x => cost m a (size O b) (x (some b))) T ∧
        (∫ x, cost m a (size O b) (x (some b)) ∂T) ≤ budget s.K b.1 := by
  have h (b : Option Block) : length O b ≤ pieceLength (level b) := by
    cases b with
    | none => exact Nat.zero_le _
    | some b => exact (sizes O b).2
  choose R prob first second intg err using
    fun b : Option Block => s.one (level b) (length O b) (h b)
  refine ⟨Measure.infinitePi R,inferInstance,iid_pick R first (letter_inj O),
    iid_pick R second (address_inj O),?_⟩
  intro b
  have he := measurePreserving_eval_infinitePi R (some b)
  refine ⟨he.integrable_comp_of_integrable (intg (some b)),?_⟩
  have hi := integral_map (μ:=Measure.infinitePi R) he.measurable.aemeasurable (cost_m m a (size O b)).aestronglyMeasurable
  rw [he.map_eq] at hi
  exact hi.symm.trans_le (err (some b))

end Irregular.Endpoint
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.Endpoint
open scoped Classical

variable (O : Set ℕ)

variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {μ : Measure Ω} {ν : Measure D} [IsProbabilityMeasure ν]
    {p : Measure ℝ} [IsProbabilityMeasure p] {m a : ℝ}
    {X Y : ℕ → D → ℝ} {z : ℕ}

def err (X Y : ℕ → D → ℝ) (z : ℕ) (m a : ℝ) (b : Block) (x : D) :=
  pieceError (centeredLetters Y O m x) (comparisonPath X O z a x) b.1 b.2.val

theorem err_m (hx : ∀ j, Measurable (X j)) (hy : ∀ j, Measurable (Y j)) (b : Block) :
    Measurable (err O X Y z m a b) := by
  have h₁ (t : ℕ) : Measurable fun x => centeredLetters Y O m x t :=
    (Finset.measurable_fun_sum _ fun i _ => hy i).sub measurable_const
  have h₂ (t : ℕ) : Measurable fun x => comparisonPath X O z a x t :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ => hx _)
  exact (show Measurable (fun x : ℝ => |x|) from continuous_abs.measurable).comp
    (((h₁ (right b)).sub (h₁ (left b))).sub ((h₂ (right b)).sub (h₂ (left b))))

omit [MeasurableSpace D] in
theorem err_eq (y : D) (x : Table) (hy : ∀ i, Y i y = scores O x i)
    (hx : ∀ i, X (2*i+z) y = gauss O x i) (b : Block) :
    err O X Y z m a b y = cost m a (size O b) (x (some b)) := by
  have h₁ (t : ℕ) : centeredLetters Y O m y t =
      centeredLetters (fun j (_ : Unit) => scores O x j) O m () t := by
    unfold centeredLetters maskedSum
    simp only [hy]
  have h₂ (t : ℕ) : comparisonPath X O z a y t =
      a * ∑ i ∈ range (observationCount O t), gauss O x i := by
    unfold comparisonPath streamWalk
    simp only [hx]
  unfold err pieceError
  rw [h₁,h₁,h₂,h₂]
  exact identity O x m a b

end Irregular.Endpoint
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.Endpoint
open scoped Classical

variable (O : Set ℕ)

open SequenceLaw
variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {μ : Measure Ω} {ν : Measure D} [IsProbabilityMeasure ν]
    {p : Measure ℝ} [IsProbabilityMeasure p] {m a : ℝ}
    {X Y : ℕ → D → ℝ} {z : ℕ}

theorem endpoint_of_table (s : Scalar p m a) {f : Ω → D} (hf : MeasurePreserving f μ ν)
    (hx : ∀ j, Measurable (X j))
    (hy : MeasurePreserving (fun x j => Y j x) ν (seqLaw p))
    {T : Measure Table} {g : Ω → Table} (hg : MeasurePreserving g μ T)
    (h₁ : ∀ x i, Y i (f x) = scores O (g x) i)
    (h₂ : ∀ x i, X (2*i+z) (f x) = gauss O (g x) i)
    (hc : ∀ b : Block, Integrable (fun x => cost m a (size O b) (x (some b))) T ∧
        (∫ x, cost m a (size O b) (x (some b)) ∂T) ≤ budget s.K b.1) :
    Nonempty (EndpointCoupling ν X Y O z m a) := by
  have hm (j : ℕ) : MeasurePreserving (Y j) ν p :=
    (measurePreserving_eval_infinitePi (fun _ => p) j).comp hy
  have hi : iIndepFun Y ν :=
    pull_iid hy (fun j => measurable_pi_apply j)
      (iIndepFun_infinitePi (X:=fun _ x => x) (fun _ => measurable_id))
  have hcost (b : Block) : Integrable (err O X Y z m a b) ν ∧
      (∫ x, err O X Y z m a b x ∂ν) ≤ budget s.K b.1 := by
    have he : (err O X Y z m a b) ∘ f =
        (fun x : Table => cost m a (size O b) (x (some b))) ∘ g :=
      funext fun x => err_eq O (f x) (g x) (h₁ x) (h₂ x) b
    have hme := err_m (z:=z) (m:=m) (a:=a) O hx (fun j => (hm j).measurable) b
    constructor
    · rw [← hf.map_eq,integrable_map_measure hme.aestronglyMeasurable hf.measurable.aemeasurable,he]
      exact hg.integrable_comp_of_integrable (hc b).1
    rw [← pull_mean hf hme.aestronglyMeasurable]
    exact (congrArg (fun k : Ω → ℝ => ∫ x, k x ∂μ) he).trans_le
      ((pull_mean hg (hc b).1.aestronglyMeasurable).trans_le (hc b).2)
  exact ⟨⟨s.low,s.high,s.K,s.width,s.bound,hi,fun j => (hm j).measurable,
    fun j => (hm j).quasiMeasurePreserving.ae s.bounded,
    fun j => (pull_mean (hm j) (g:=id) measurable_id.aestronglyMeasurable).trans s.mean,
    fun l k hk => (hcost ⟨l,⟨k,hk⟩⟩).1,fun l k hk => (hcost ⟨l,⟨k,hk⟩⟩).2⟩⟩

end Irregular.Endpoint
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.Endpoint
open scoped Classical

variable (O : Set ℕ)

open RowModel
variable {p q : Measure ℝ} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {m a χ σ : ℝ}

set_option maxHeartbeats 1600000 in
theorem assemble (u : Scalar p χ σ) (v : Scalar q m a) :
    ∃ R : Measure ScoreSpace, IsProbabilityMeasure R ∧
      MeasurePreserving Prod.fst R ((seqLaw p).prod (seqLaw q)) ∧
      MeasurePreserving Prod.snd R (seqLaw std) ∧
      Nonempty (EndpointCoupling R normals letterScore O 0 m a) ∧
      Nonempty (EndpointCoupling R normals scaleScore Set.univ 1 χ σ) := by
  obtain ⟨U,hu,hu₁,hu₂,hu₃⟩ := make_table Set.univ u
  obtain ⟨V,hv,hv₁,hv₂,hv₃⟩ := make_table O v
  let f : Table × Table → ScoreSpace := fun x =>
    ((scores Set.univ x.1,scores O x.2),merge (gauss Set.univ x.1,gauss O x.2))
  have hs := hu₁.prod hv₁
  have hg := (merge_law std).comp (hu₂.prod hv₂)
  have hm : Measurable f := hs.measurable.prodMk hg.measurable
  let R := (U.prod V).map f
  have hR : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    inferInstance
  have hf : MeasurePreserving f (U.prod V) R := ⟨hm,rfl⟩
  have h₁ : MeasurePreserving Prod.fst R ((seqLaw p).prod (seqLaw q)) := by
    refine ⟨measurable_fst,?_⟩
    rw [← hf.map_eq,Measure.map_map measurable_fst hm]
    exact hs.map_eq
  have h₂ : MeasurePreserving Prod.snd R (seqLaw std) := by
    refine ⟨measurable_snd,?_⟩
    rw [← hf.map_eq,Measure.map_map measurable_snd hm]
    exact hg.map_eq
  have hn (j : ℕ) : Measurable (normals j) := (measurable_pi_apply j).comp measurable_snd
  refine ⟨R,hR,h₁,h₂,?_,?_⟩
  · exact endpoint_of_table O v hf hn (measurePreserving_snd.comp h₁)
      (measurePreserving_snd (μ:=U) (ν:=V)) (fun _ _ => rfl)
      (fun x i => merge_even (gauss Set.univ x.1,gauss O x.2) i) hv₃
  · exact endpoint_of_table Set.univ u hf hn (measurePreserving_fst.comp h₁)
      (measurePreserving_fst (μ:=U) (ν:=V)) (fun _ _ => rfl)
      (fun x i => merge_odd (gauss Set.univ x.1,gauss O x.2) i) hu₃

end Irregular.Endpoint
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.Endpoint
open scoped Classical

variable (O : Set ℕ)

open SequenceLaw
variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E] [Nonempty D] [StandardBorelSpace D]
    {μ : Measure D} {ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem lift_pair {f : D → ℝ} {g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    {J : Measure (ℝ × ℝ)} [IsProbabilityMeasure J]
    (h₁ : MeasurePreserving Prod.fst J (μ.map f)) (h₂ : MeasurePreserving Prod.snd J (ν.map g)) :
    ∃ R : Measure (D × E), IsProbabilityMeasure R ∧
      MeasurePreserving Prod.fst R μ ∧ MeasurePreserving Prod.snd R ν ∧
      MeasurePreserving (fun z => (f z.1,g z.2)) R J := by
  obtain ⟨P,hP,hp,hj⟩ := lift_joint (show MeasurePreserving f μ (μ.map f) from ⟨hf,rfl⟩) h₁
  have hps : MeasurePreserving Prod.snd P (ν.map g) := h₂.comp hj
  have swap : MeasurePreserving Prod.swap (P.map Prod.swap) P := by
    refine ⟨measurable_swap,?_⟩
    rw [Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  have prob : IsProbabilityMeasure (P.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr hP
  obtain ⟨S,hS,hg₁,hg₂⟩ := lift_joint (show MeasurePreserving g ν (ν.map g) from ⟨hg,rfl⟩)
    (show MeasurePreserving Prod.fst (P.map Prod.swap) (ν.map g) from hps.comp swap)
  have hR : IsProbabilityMeasure (S.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr hS
  have back : MeasurePreserving Prod.swap (S.map Prod.swap) S := by
    refine ⟨measurable_swap,?_⟩
    rw [Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  have hs := swap.comp (hg₂.comp back)
  exact ⟨_,hR,hp.comp hs,hg₁.comp back,hj.comp hs⟩

end Irregular.Endpoint
end
end

section
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular.Endpoint
open scoped Classical

variable (O : Set ℕ)

open SequenceLaw
variable {p : Measure ℝ} [IsProbabilityMeasure p] {m a K : ℝ}

def total (m : ℝ) (n : ℕ) (x : Scales) := ∑ i ∈ range n, (x i - m)
def normalTotal (a : ℝ) (n : ℕ) (x : Scales) := a * ∑ i ∈ range n, x i
def gap (z : ℝ × ℝ) := |z.1-z.2|

def Estimate (p : Measure ℝ) (m a K : ℝ) : Prop :=
  ∀ l n, n ≤ pieceLength l →
    ∃ J : Measure (ℝ × ℝ), IsProbabilityMeasure J ∧
      MeasurePreserving Prod.fst J ((seqLaw p).map (total m n)) ∧
      MeasurePreserving Prod.snd J ((seqLaw std).map (normalTotal a n)) ∧
      Integrable gap J ∧ (∫ z, gap z ∂J) ≤ budget K l

theorem from_estimate (h : Estimate p m a K) (hK : 2 ≤ K)
    {u v : ℝ} (huv : u < v) (hb : ∀ᵐ y ∂p, y ∈ Set.Icc u v)
    (hm : (∫ y, y ∂p) = m) : Nonempty (Scalar p m a) := by
  refine ⟨⟨u,v,K,huv,hK,hb,hm,?_⟩⟩
  intro l n hn
  obtain ⟨J,hJ,h₁,h₂,hi,he⟩ := h l n hn
  have hf : Measurable (total m n) :=
    Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).sub measurable_const
  have hg : Measurable (normalTotal a n) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
  obtain ⟨R,hR,hf₁,hg₁,hfg⟩ := lift_pair hf hg h₁ h₂
  exact ⟨R,hR,hf₁,hg₁,hfg.integrable_comp_of_integrable hi,
    (pull_mean hfg hi.aestronglyMeasurable).trans_le he⟩

end Irregular.Endpoint
end
end

section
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
variable {B : Type*} [MeasurableSpace B]
open SequenceLaw

open Endpoint
variable [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] [StandardBorelSpace I]

set_option maxHeartbeats 1500000 in
theorem sum_reduction {r : Resets} (hr : e.r = sparseResets r)
    (hB : 0 ≤ e.B) (hfee : ∀ j, 0 ≤ e.r.g j)
    (hμ : ∀ᵐ u ∂μ₀, u ∈ Set.Icc (-(e.B-e.l.H)) (e.B-e.l.H))
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (hinfo : (∫ t, t ∂infoLaw e.b (weights e.b)) = m₀)
    {K₁ K₂ : ℝ} (hk₁ : 2 ≤ K₁) (hk₂ : 2 ≤ K₂)
    (h₁ : Estimate (m.map log) χ σ K₁)
    (h₂ : Estimate (infoLaw e.b (weights e.b)) m₀ (√v) K₂)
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
  have hz : MeasurePreserving log m (m.map log) := ⟨measurable_log,rfl⟩
  have hμ' : (∫ t, t ∂m.map log) = χ :=
    (pull_mean hz (g:=id) measurable_id.aestronglyMeasurable).symm.trans hmean.symm
  have hb : ∀ᵐ y ∂m.map log, y ∈ Set.Icc (-e.l.H-1) (e.l.H+1) := by
    simp only [Set.mem_Icc]
    rw [ae_map_iff (measurable_log.aemeasurable) measurableSet_Icc]
    filter_upwards [e.l.positive] with t ht
    obtain ⟨hl,hu⟩ := abs_le.mp ht.2
    exact ⟨by linarith,by linarith⟩
  obtain ⟨s⟩ := from_estimate h₁ hk₁ (by linarith [e.l.H_nonneg]) hb hμ'
  obtain ⟨c,hc⟩ := (Set.finite_range (fun x => |info e.b x|)).bddAbove
  have hb' : ∀ᵐ y ∂infoLaw e.b (weights e.b), y ∈ Set.Icc (-|c|-1) (|c|+1) := by
    unfold infoLaw
    simp only [Set.mem_Icc]
    rw [ae_map_iff (measurable_of_countable (info e.b)).aemeasurable measurableSet_Icc]
    filter_upwards with x
    have hu : |info e.b x| ≤ c := hc (Set.mem_range_self x)
    obtain ⟨hl,hr'⟩ := abs_le.mp (hu.trans (le_abs_self _))
    exact ⟨by linarith,by linarith⟩
  obtain ⟨t⟩ := from_estimate h₂ hk₂ (by linarith [abs_nonneg c]) hb' hinfo
  obtain ⟨R,hR,ha,hb,⟨hL⟩,⟨hU⟩⟩ := assemble e.O s t
  exact e.score_reduction μ₀ hr hB hfee hμ m₀ v χ hσ hmean R ha hb hL hU hγ hM hupper
    hd hχ hg' hsum ν f hf hside

end RowModel
end Irregular
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Transport
open scoped Classical Topology

def uniform : Measure ℝ := volume.restrict (Ioo 0 1)
instance unif_prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform,Real.volume_Ioo]

variable (p : Measure ℝ) [IsProbabilityMeasure p]

def inv (u : ℝ) := if u ∈ Ioo (0:ℝ) 1 then sInf {x | u ≤ cdf p x} else 0

omit [IsProbabilityMeasure p] in
theorem inv_le {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    inv p u ≤ t ↔ u ≤ cdf p t := by
  let S := {x | u ≤ cdf p x}
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atBot p).eventually (gt_mem_nhds hu.1)).exists
  have hl : BddBelow S := ⟨b,fun x hx => le_of_not_gt (fun h =>
    (not_lt.mpr (show u ≤ cdf p x from hx)) ((monotone_cdf p h.le).trans_lt hb))⟩
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atTop p).eventually (lt_mem_nhds hu.2)).exists
  have hs : S.Nonempty := ⟨a,(show u < cdf p a from ha).le⟩
  have hsub : S ⊆ Ici (sInf S) := fun _ hx => csInf_le hl hx
  have hi : u ≤ cdf p (sInf S) := ContinuousWithinAt.closure_le
    (csInf_mem_closure hs hl) continuousWithinAt_const ((cdf p).right_continuous _ |>.mono hsub)
    (fun _ hx => hx)
  rw [inv,ite_eq_left hu]
  exact ⟨fun h => hi.trans (monotone_cdf p h),fun h => csInf_le hl h⟩

omit [IsProbabilityMeasure p] in
theorem inv_m : Measurable (inv p) := by
  apply measurable_of_Iic
  intro t
  have he : inv p ⁻¹' Iic t =
      (Ioo (0:ℝ) 1 ∩ Iic (cdf p t)) ∪ ((Ioo (0:ℝ) 1)ᶜ ∩ (fun _ : ℝ => (0:ℝ)) ⁻¹' Iic t) := by
    ext u
    by_cases h : u ∈ Ioo (0:ℝ) 1
    · simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_union,mem_inter_iff,mem_compl_iff,h,inv_le p h]
      simp
    · simp [inv,h]
  rw [he]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (measurableSet_Iic.preimage measurable_const))

theorem inv_law : MeasurePreserving (inv p) uniform p := by
  refine ⟨inv_m p,Measure.ext_of_Iic _ _ ?_⟩
  intro t
  rw [Measure.map_apply (inv_m p) measurableSet_Iic,uniform,
    Measure.restrict_apply (measurableSet_Iic.preimage (inv_m p))]
  have he : inv p ⁻¹' Iic t ∩ Ioo (0:ℝ) 1 = Iic (cdf p t) ∩ Ioo (0:ℝ) 1 := by
    ext u
    by_cases h : u ∈ Ioo (0:ℝ) 1
    · simpa [h] using inv_le p h t
    simp [h]
  rw [he,measure_congr (Filter.EventuallyEqSet.inter EventuallyEq.rfl Ioo_ae_eq_Ioc),
    show Iic (cdf p t) ∩ Ioc (0:ℝ) 1 = Ioc 0 (cdf p t) by
      ext u; simp only [mem_inter_iff,Set.mem_Iic,Set.mem_Ioc]; have := cdf_le_one p t; exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans this⟩⟩,
    Real.volume_Ioc,sub_zero,ofReal_cdf]

end Irregular.Transport
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Transport
open scoped Classical Topology

variable (p q : Measure ℝ)

def slope (x : ℝ) : ℝ := if cdf p x < cdf q x then 1 else -1
def test (x : ℝ) := ∫ t in (0:ℝ)..x, slope p q t

theorem slope_m : Measurable (slope p q) :=
  Measurable.ite (measurableSet_lt (monotone_cdf p).measurable (monotone_cdf q).measurable)
    measurable_const measurable_const

theorem slope_le (x : ℝ) : ‖slope p q x‖ ≤ 1 := by
  unfold slope
  split <;> simp

theorem slope_int (a b : ℝ) : IntervalIntegrable (slope p q) volume a b := by
  have h (u v : ℝ) : IntegrableOn (slope p q) (Ioc u v) :=
    (integrableOn_const (s:=Ioc u v) (C:=(1:ℝ)) (by simp)).mono'
      (slope_m p q).aestronglyMeasurable (ae_of_all _ (slope_le p q))
  exact ⟨h _ _, h _ _⟩

theorem test_sub (x y : ℝ) : test p q x - test p q y = ∫ t in y..x, slope p q t := by
  unfold test
  rw [← intervalIntegral.integral_add_adjacent_intervals (slope_int p q 0 y) (slope_int p q y x)]
  ring

theorem test_lip : LipschitzWith 1 (test p q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,test_sub,NNReal.coe_one,one_mul]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=y) (b:=x) (f:=slope p q) (C:=1) (fun t _ => slope_le p q t)

theorem test_exact {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    test p q (inv p u) - test p q (inv q u) = |inv p u - inv q u| := by
  rcases le_total (inv q u) (inv p u) with h|h
  · have he : EqOn (slope p q) (fun _ => 1) (Ioo (inv q u) (inv p u)) := by
      intro t ht
      have hp : cdf p t < u := lt_of_not_ge fun ha => ht.2.not_ge ((inv_le p hu t).mpr ha)
      have hq := (inv_le q hu t).mp ht.1.le
      exact ite_eq_left (hp.trans_le hq)
    rw [test_sub,intervalIntegral.integral_congr_Ioo_of_le h he,intervalIntegral.integral_const,
      abs_of_nonneg (sub_nonneg.mpr h),smul_eq_mul,mul_one]
  have he : EqOn (slope p q) (fun _ => -1) (Ioo (inv p u) (inv q u)) := by
    intro t ht
    have hq : cdf q t < u := lt_of_not_ge fun ha => ht.2.not_ge ((inv_le q hu t).mpr ha)
    have hp := (inv_le p hu t).mp ht.1.le
    exact ite_eq_right (hq.trans_le hp).not_gt
  rw [test_sub,intervalIntegral.integral_symm,
    intervalIntegral.integral_congr_Ioo_of_le h he,intervalIntegral.integral_const,
    abs_of_nonpos (sub_nonpos.mpr h),smul_eq_mul]
  ring

end Irregular.Transport
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Transport
open scoped Classical
open SequenceLaw Endpoint
variable {p q : Measure ℝ} [IsProbabilityMeasure p] [IsProbabilityMeasure q]

omit [IsProbabilityMeasure p] in
theorem test_int (q : Measure ℝ) (hp : Integrable id p) :
    Integrable (test p q) p := by
  apply hp.mono ((test_lip p q).continuous.measurable.aestronglyMeasurable)
  filter_upwards with t
  simpa [dist_zero_right,show test p q 0 = 0 by simp [test]] using (test_lip p q).dist_le_mul t 0

def joint (p q : Measure ℝ) := uniform.map (fun u => (inv p u,inv q u))

theorem transport (hp : Integrable id p) (hq : Integrable id q) :
    IsProbabilityMeasure (joint p q) ∧ MeasurePreserving Prod.fst (joint p q) p ∧
    MeasurePreserving Prod.snd (joint p q) q ∧ Integrable gap (joint p q) ∧
    (∫ z, gap z ∂joint p q) = (∫ x, test p q x ∂p) - ∫ y, test p q y ∂q := by
  let f := fun u => (inv p u, inv q u)
  have hm : Measurable f := (inv_m p).prodMk (inv_m q)
  have hf : MeasurePreserving f uniform (joint p q) := ⟨hm,rfl⟩
  have h₁ : MeasurePreserving Prod.fst (joint p q) p := by
    refine ⟨measurable_fst,?_⟩
    rw [← hf.map_eq,Measure.map_map measurable_fst hm]
    exact (inv_law p).map_eq
  have h₂ : MeasurePreserving Prod.snd (joint p q) q := by
    refine ⟨measurable_snd,?_⟩
    rw [← hf.map_eq,Measure.map_map measurable_snd hm]
    exact (inv_law q).map_eq
  have hi : Integrable gap (joint p q) :=
    ((h₁.integrable_comp_of_integrable hp).sub (h₂.integrable_comp_of_integrable hq)).abs
  have ht : Integrable (test p q) q := by
    apply hq.mono ((test_lip p q).continuous.measurable.aestronglyMeasurable)
    filter_upwards with t
    simpa [dist_zero_right,show test p q 0 = 0 by simp [test]] using (test_lip p q).dist_le_mul t 0
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,h₁,h₂,hi,?_⟩
  rw [← pull_mean hf hi.aestronglyMeasurable,← pull_mean (inv_law p) (test_int q hp).aestronglyMeasurable,
    ← pull_mean (inv_law q) ht.aestronglyMeasurable,
    ← integral_sub (f:=fun x => test p q (inv p x)) (g:=fun x => test p q (inv q x)) ((inv_law p).integrable_comp_of_integrable (test_int q hp))
      ((inv_law q).integrable_comp_of_integrable ht)]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ u ∂uniform, u ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo]
    with u hu
  exact (test_exact p q hu).symm

end Irregular.Transport
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
noncomputable section
namespace Irregular.Transport
open scoped Classical
open SequenceLaw Endpoint
variable {p : Measure ℝ} [IsProbabilityMeasure p] {m a K : ℝ}

def Dual (p : Measure ℝ) (m a K : ℝ) : Prop :=
  ∀ l n, n ≤ pieceLength l → ∀ f : ℝ → ℝ, LipschitzWith 1 f → f 0 = 0 →
    (∫ x, f (total m n x) ∂seqLaw p) -
    (∫ x, f (normalTotal a n x) ∂seqLaw std) ≤ Endpoint.budget K l

theorem int_total (hp : Integrable id p) (m : ℝ) (n : ℕ) :
    Integrable (total m n) (seqLaw p) := by
  apply integrable_finsetSum
  intro i _
  exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => p) i).integrable_comp_of_integrable hp).sub
    (integrable_const _)

theorem int_normal (a : ℝ) (n : ℕ) : Integrable (normalTotal a n) (seqLaw std) := by
  have h : Integrable id std :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => std) i).integrable_comp_of_integrable h

theorem dual_to_estimate (hp : Integrable id p) (h : Dual p m a K) : Estimate p m a K := by
  intro l n hn
  let P := (seqLaw p).map (total m n)
  let Q := (seqLaw std).map (normalTotal a n)
  have hf : Measurable (total m n) :=
    Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).sub measurable_const
  have hg : Measurable (normalTotal a n) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr
    inferInstance
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr
    inferInstance
  have hp' : Integrable id P :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable).mpr (int_total hp m n)
  have hq' : Integrable id Q :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hg.aemeasurable).mpr (int_normal a n)
  obtain ⟨hJ,h₁,h₂,hi,he⟩ := transport hp' hq'
  refine ⟨_,hJ,h₁,h₂,hi,he.trans_le ?_⟩
  have ht := (test_lip P Q).continuous.measurable
  unfold P Q
  rw [integral_map hf.aemeasurable ht.aestronglyMeasurable,
    integral_map hg.aemeasurable ht.aestronglyMeasurable]
  exact h l n hn (test P Q) (test_lip P Q) (by simp [test])

end Irregular.Transport
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

def heat (b : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ z, f (x+b*z) ∂std
def flux (b : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ z, z*f (x+b*z) ∂std
def tilt (t z : ℝ) := exp (t*z-t^2/2)

theorem translate {f : ℝ → ℝ} (hf : Measurable f) (b x t : ℝ) :
    heat b f (x+b*t) = ∫ z, tilt t z * f (x+b*z) ∂std := by
  have h : heat b f (x+b*t) = ∫ z, f (x+b*z) ∂(gaussianReal t 1) := by
    have he : std.map (· + t) = gaussianReal t 1 := by
      rw [std,gaussianReal_map_add_const,zero_add]
    rw [← he,integral_map (by fun_prop) (show Measurable (fun z => f (x+b*z)) from hf.comp (by fun_prop : Measurable (fun z => x+b*z))).aestronglyMeasurable]
    unfold heat
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact congrArg f (show x+b*t+b*z=x+b*(z+t) by ring)
  rw [h,std,integral_gaussianReal_eq_integral_smul (by norm_num),
    integral_gaussianReal_eq_integral_smul (by norm_num)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul,gaussianPDFReal,tilt,NNReal.coe_one,sub_zero,mul_one]
  rw [← mul_assoc, mul_assoc _ (exp _) (exp _),← exp_add]
  ring_nf

theorem exp_int (t : ℝ) : Integrable (fun z => exp (t*|z|)) std :=
  integrable_exp_mul_abs (X:=id) (integrable_exp_mul_gaussianReal _)
    (integrable_exp_mul_gaussianReal _)

theorem tilt_deriv (z c t : ℝ) :
    HasDerivAt (fun u => tilt u z * c) (tilt t z * (z-t)*c) t := by
  unfold tilt
  convert! ((((hasDerivAt_id' t).mul_const z).sub
    (((hasDerivAt_id' t).pow 2).div_const 2)).exp.mul_const c) using 1
  simp only [Pi.sub_apply, Pi.pow_apply]
  ring

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

variable {f : ℝ → ℝ} {L : NNReal}

theorem linear_bound (hf : LipschitzWith L f) (x b z : ℝ) :
    |f (x+b*z)| ≤ (|f x|+L*|b|)*exp |z| := by
  have h := hf.dist_le_mul (x+b*z) x
  rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_mul] at h
  have hz := add_one_le_exp |z|
  have hz₁ : 1 ≤ exp |z| := by linarith [abs_nonneg z]
  have hz₂ : |z| ≤ exp |z| := by linarith
  calc
    _ ≤ |f x| + L*|b| *|z| := by
      linarith [abs_sub_abs_le_abs_sub (f (x+b*z)) (f x)]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) hz₁)
        (mul_le_mul_of_nonneg_left hz₂ (by positivity))

theorem tilt_bound (hf : LipschitzWith L f) (x b z t : ℝ) (ht : |t| ≤ 1) :
    ‖tilt t z * (z-t)*f (x+b*z)‖ ≤ (|f x|+L*|b|)*exp (3*|z|) := by
  have h₁ : |tilt t z| ≤ exp |z| := by
    rw [tilt,abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    have h : t*z ≤ |z| := calc
      _ ≤ |t*z| := le_abs_self _
      _ = |t| * |z| := abs_mul _ _
      _ ≤ |z| := mul_le_of_le_one_left (abs_nonneg _) ht
    linarith [sq_nonneg t]
  have h₂ : |z-t| ≤ exp |z| := (abs_sub z t).trans
    ((add_le_add_right ht _).trans (add_one_le_exp _))
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (exp_pos _).le)
    (linear_bound hf x b z) (abs_nonneg _) (by positivity)).trans ?_
  rw [show (3:ℝ)*|z|=|z|+|z|+|z| by ring,exp_add,exp_add]
  exact le_of_eq (by ring)

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

variable {f : ℝ → ℝ} {L : NNReal}

theorem heat_int (hf : LipschitzWith L f) (b x : ℝ) :
    Integrable (fun z => f (x+b*z)) std := by
  apply ((exp_int 1).const_mul (|f x|+L*|b|)).mono'
    (hf.continuous.comp (show Continuous (fun z => x+b*z) by fun_prop)).aestronglyMeasurable
  filter_upwards with z
  simpa using linear_bound hf x b z

theorem moving (hf : LipschitzWith L f) (b x : ℝ) :
    Integrable (fun z => z*f (x+b*z)) std ∧
    HasDerivAt (fun t => heat b f (x+b*t)) (flux b f x) 0 := by
  let F := fun t z => tilt t z * f (x+b*z)
  let G := fun t z => tilt t z * (z-t) * f (x+b*z)
  let C := |f x|+L*|b|
  have hc := hf.continuous
  have hm (t : ℝ) : Continuous (F t) := by unfold F tilt; fun_prop
  have hm' : Continuous (G 0) := by unfold G tilt; fun_prop
  have hi : Integrable (F 0) std := by simpa [F,tilt] using heat_int hf b x
  have hs : Icc (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) hs (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    hi hm'.aestronglyMeasurable
    (ae_of_all _ (fun z t ht => tilt_bound hf x b z t (abs_le.mpr ht)))
    ((exp_int 3).const_mul C)
    (ae_of_all _ fun z t _ => tilt_deriv z (f (x+b*z)) t)
  have he : (fun t => heat b f (x+b*t)) = (fun t => ∫ z, F t z ∂std) :=
    funext (translate hf.continuous.measurable b x)
  rw [he]
  simpa [G,flux,tilt] using h

theorem heat_deriv (hf : LipschitzWith L f) {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    HasDerivAt (heat b f) (flux b f x / b) x := by
  have hd : HasDerivAt (fun t => (t-x)/b) (1/b) x :=
    ((hasDerivAt_id' x).sub_const x).div_const b
  have h := (moving hf b x).2
  have h' : HasDerivAt (fun t => heat b f (x+b*t)) (flux b f x) ((x-x)/b) := by simpa using h
  have he := h'.comp x hd
  have eq : (fun t => heat b f (x+b*t)) ∘ (fun t => (t-x)/b) = heat b f := by
    ext t
    simp [mul_div_cancel₀ _ hb]
  rw [eq] at he
  simpa [div_eq_mul_inv] using he

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

variable {f : ℝ → ℝ} {L : NNReal}

def mass : NNReal := ⟨∫ z, |z| ∂std,integral_nonneg (fun _ => abs_nonneg _)⟩

theorem abs_int : Integrable (fun z => |z|) std := by
  have h : Integrable id std := (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  exact h.abs

theorem flux_lip (hf : LipschitzWith L f) (b : ℝ) : LipschitzWith (mass*L) (flux b f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_mul,flux,flux,← integral_sub
    (moving hf b x).1 (moving hf b y).1]
  have he : ↑mass * (L:ℝ) * |x-y| = ∫ z, |z| * (L:ℝ) * |x-y| ∂std := by
    rw [integral_mul_const,integral_mul_const]
    rfl
  rw [he,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((abs_int.mul_const (L:ℝ)).mul_const |x-y|)
    (ae_of_all _ (fun z => ?_))
  have h := hf.dist_le_mul (x+b*z) (y+b*z)
  rw [Real.dist_eq,Real.dist_eq,add_sub_add_right_eq_sub] at h
  rw [Real.norm_eq_abs,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem heat_lip (hf : LipschitzWith L f) (b : ℝ) : LipschitzWith L (heat b f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,heat,heat,← integral_sub (heat_int hf b x) (heat_int hf b y),
    ← Real.norm_eq_abs]
  have he : (L:ℝ) * |x-y| = ∫ _ : ℝ, (L:ℝ) * |x-y| ∂std := by simp
  rw [he]
  refine norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ (fun z => ?_))
  have h := hf.dist_le_mul (x+b*z) (y+b*z)
  rw [Real.dist_eq,Real.dist_eq,add_sub_add_right_eq_sub] at h
  exact h

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

variable {f : ℝ → ℝ} {L : NNReal}

theorem twice {b : ℝ} (hb : b ≠ 0) (hf : LipschitzWith L f) (x : ℝ) :
    HasDerivAt (heat b (heat b f)) (heat b (flux b f) x / b) x := by
  let F := fun t z => heat b f (t+b*z)
  let G := fun t z => flux b f (t+b*z) / b
  have hd (t z : ℝ) : HasDerivAt (fun u => F u z) (G t z) t := by
    simpa [F,G,Function.comp_def] using
      (heat_deriv hf hb (t+b*z)).comp t ((hasDerivAt_id' t).add_const (b*z))
  have h₀ := (heat_lip hf b).continuous
  have h₁ := (flux_lip hf b).continuous
  have hm (t : ℝ) : Continuous (F t) := by unfold F; fun_prop
  have hm' : Continuous (G x) := by unfold G; fun_prop
  have hb' (z t : ℝ) : ‖G t z‖ ≤ (L:ℝ) := by
    unfold G
    rw [← (heat_deriv hf hb (t+b*z)).deriv]
    exact norm_deriv_le_of_lipschitz (heat_lip hf b)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (x₀:=x) univ_mem
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    (heat_int (heat_lip hf b) b x) hm'.aestronglyMeasurable
    (ae_of_all _ (fun z t _ => hb' z t)) (integrable_const (L:ℝ))
    (ae_of_all _ fun z t _ => hd t z)
  have he : (∫ z, G x z ∂std) = heat b (flux b f) x / b := by
    unfold G heat
    rw [integral_div]
  exact he ▸ h.2

theorem second {b : ℝ} (hb : b ≠ 0) (hf : LipschitzWith L f) (x : ℝ) :
    HasDerivAt (fun u => heat b (flux b f) u / b)
      (flux b (flux b f) x / b / b) x :=
  (heat_deriv (flux_lip hf b) hb x).div_const b

end Irregular.Heat
end
end

section
open Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology


theorem small {r c : ℝ} (hr : 0 ≤ r) {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hf : f 0 = 0) (hg : ∀ x, |x| ≤ r → |g x| ≤ c) {y : ℝ} (hy : |y| ≤ r) :
    |f y| ≤ c * |y| := by
  have h₀ : (0:ℝ) ∈ Icc (-r) r := abs_le.mp (by simpa using hr : |(0:ℝ)| ≤ r)
  have he := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (h x).hasDerivWithinAt)
    (fun x hx => by simpa using hg x (abs_le.mpr hx)) h₀ (show y ∈ Icc (-r) r from abs_le.mp hy)
  simpa [hf] using he

theorem cubic {f g k : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (k x) x)
    {C : ℝ} (hc : 0 ≤ C) (hk : ∀ x y, |k x - k y| ≤ C*|x-y|) (x h : ℝ) :
    |f (x+h) - (f x + g x*h + k x*h^2/2)| ≤ C*|h|^3 := by
  let A := fun t => f (x+t) - (f x + g x*t + k x*t^2/2)
  let B := fun t => g (x+t) - (g x + k x*t)
  let D := fun t => k (x+t) - k x
  have ha (t : ℝ) : HasDerivAt A (B t) t := by
    have ht := hasDerivAt_id' t
    have hw := ((hf (x+t)).comp t (ht.const_add x)).sub
      (((ht.const_mul (g x)).const_add (f x)).add
        (((ht.pow 2).const_mul (k x)).div_const 2))
    convert! hw using 1
    simp [B]
    ring
  have hb (t : ℝ) : HasDerivAt B (D t) t := by
    have ht := hasDerivAt_id' t
    simpa [B,D,Function.comp_def] using! ((hg (x+t)).comp t (ht.const_add x)).sub
      ((ht.const_mul (k x)).const_add (g x))
  have hd (t : ℝ) (ht : |t| ≤ |h|) : |D t| ≤ C * |h| := by
    simpa [D] using (hk (x+t) x).trans (mul_le_mul_of_nonneg_left
      (show |x+t-x| ≤ |h| by simpa using ht) hc)
  have hb' (t : ℝ) (ht : |t| ≤ |h|) : |B t| ≤ C * |h| * |h| :=
    (small (abs_nonneg h) hb (by simp [B]) hd ht).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
  have he := small (abs_nonneg h) ha (by simp [A]) hb' (le_refl |h|)
  exact he.trans (le_of_eq (by ring))

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

variable {f : ℝ → ℝ}

def twiceHeat (b : ℝ) (f : ℝ → ℝ) := heat b (heat b f)
def first (b : ℝ) (f : ℝ → ℝ) (x : ℝ) := heat b (flux b f) x / b
def curvature (b : ℝ) (f : ℝ → ℝ) (x : ℝ) := flux b (flux b f) x / b / b

theorem heat_cubic {b : ℝ} (hb : b ≠ 0) (hf : LipschitzWith 1 f) (x h : ℝ) :
    |twiceHeat b f (x+h) -
      (twiceHeat b f x + first b f x*h + curvature b f x*h^2/2)| ≤
      ((mass:ℝ)^2/b^2) * |h|^3 := by
  apply cubic (twice hb hf) (second hb hf) (by positivity)
  intro y z
  have hl := (flux_lip (flux_lip hf b) b).dist_le_mul y z
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_one,mul_one] at hl
  rw [← sub_div,← sub_div,abs_div,abs_div,div_div,← sq,sq_abs]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by simpa only [sq] using hl) (sq_nonneg _)

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

variable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ}

structure Centered (μ : Measure Ω) (X : Ω → ℝ) (v : ℝ) : Prop where
  int₁ : Integrable X μ
  int₂ : Integrable (fun z => (X z)^2) μ
  int₃ : Integrable (fun z => |X z|^3) μ
  mean : (∫ z, X z ∂μ) = 0
  variance : (∫ z, (X z)^2 ∂μ) = v

def moment (μ : Measure Ω) (X : Ω → ℝ) := ∫ z, |X z|^3 ∂μ

def poly (c u w t : ℝ) := c + u*t + w*t^2/2

theorem polynomial (hx : Centered μ X v) (c u w : ℝ) :
    Integrable (fun z => poly c u w (X z)) μ ∧
    (∫ z, poly c u w (X z) ∂μ) = c + w*v/2 := by
  have h₁ : Integrable (fun z => c + u*X z) μ := (integrable_const (μ:=μ) c).add (hx.int₁.const_mul u)
  have h₂ := (hx.int₂.const_mul w).div_const 2
  refine ⟨h₁.add h₂,?_⟩
  unfold poly
  rw [integral_add h₁ h₂,integral_add (integrable_const _) (hx.int₁.const_mul u),
    integral_div,integral_const_mul,integral_const_mul,hx.mean,hx.variance]
  simp

theorem replacement (hx : Centered μ X v)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    |(∫ z, twiceHeat b f (x+X z) ∂μ) -
        (twiceHeat b f x + curvature b f x*v/2)| ≤
      ((mass:ℝ)^2/b^2)*moment μ X := by
  let c := twiceHeat b f x
  let u := first b f x
  let w := curvature b f x
  let A := (mass:ℝ)^2/b^2
  let g := fun z => twiceHeat b f (x+X z)
  let r := fun z => g z - poly c u w (X z)
  have hm : AEStronglyMeasurable g μ :=
    (heat_lip (heat_lip hf b) b).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add hx.int₁.aestronglyMeasurable)
  obtain ⟨hi,he⟩ := polynomial hx c u w
  have hw : ∀ᵐ z ∂μ, ‖r z‖ ≤ A * |X z|^3 :=
    ae_of_all _ fun z => heat_cubic hb hf x (X z)
  have hi' : Integrable r μ := (hx.int₃.const_mul A).mono' (hm.sub hi.aestronglyMeasurable) hw
  have hg : Integrable g μ := by
    simpa only [r,Pi.sub_def,Pi.add_def,sub_add_cancel] using hi'.add hi
  have ha := norm_integral_le_of_norm_le (hx.int₃.const_mul A) hw
  unfold r at ha
  rw [integral_sub hg hi,he,Real.norm_eq_abs,integral_const_mul] at ha
  exact ha

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {ν : Measure D} [IsProbabilityMeasure ν] {Y : D → ℝ} {v : ℝ}

theorem matched (hx : Centered μ X v) (hy : Centered ν Y v)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    |(∫ z, twiceHeat b f (x+X z) ∂μ) - (∫ z, twiceHeat b f (x+Y z) ∂ν)| ≤
      ((mass:ℝ)^2/b^2)*(moment μ X + moment ν Y) := by
  rw [mul_add]
  refine (abs_sub_le _ (twiceHeat b f x + curvature b f x*v/2) _).trans
    (add_le_add (replacement hx hf hb x) ?_)
  rw [abs_sub_comm]
  exact replacement hy hf hb x

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

open SequenceLaw
variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {ν : Measure D} [IsProbabilityMeasure ν] {Y : D → ℝ} {f : ℝ → ℝ}

theorem composition (hf : LipschitzWith 1 f) (hx : Integrable X μ) :
    Integrable (fun z => f (X z)) μ := by
  apply ((integrable_const (μ:=μ) |f 0|).add hx.abs).mono'
    (hf.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable)
  filter_upwards with z
  have h := hf.dist_le_mul (X z) 0
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,sub_zero] at h
  rw [Real.norm_eq_abs]
  change |f (X z)| ≤ |f 0| + |X z|
  linarith [abs_sub_abs_le_abs_sub (f (X z)) (f 0)]

theorem split_avg (hf : LipschitzWith 1 f) (hx : Integrable X μ) (hy : Integrable Y ν)
    (x : ℝ) :
    (∫ z, f (x + (X z.1 + Y z.2)) ∂μ.prod ν) =
    ∫ u, ∫ w, f (x + X u + Y w) ∂ν ∂μ := by
  simp only [add_assoc]
  exact integral_prod _ (composition hf ((integrable_const x).add ((hx.comp_fst ν).add (hy.comp_snd μ))))

theorem outer_int (hf : LipschitzWith 1 f) (hx : Integrable X μ) (hy : Integrable Y ν)
    (x : ℝ) : Integrable (fun u => ∫ w, f (x + X u + Y w) ∂ν) μ := by
  simp only [add_assoc]
  exact (composition hf ((integrable_const x).add ((hx.comp_fst ν).add (hy.comp_snd μ)))).integral_prod_left

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

open SequenceLaw
open Finset hiding Icc Ioc Ioo Ico

variable {p : Measure ℝ} [IsProbabilityMeasure p]
    {g f : ℝ → ℝ}

def sumVar (g : ℝ → ℝ) (n : ℕ) (x : Scales) := ∑ i ∈ range n, g (x i)
def avg (p : Measure ℝ) (g f : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∫ z, f (x+sumVar g n z) ∂seqLaw p

theorem sum_m (hg : Measurable g) (n : ℕ) : Measurable (sumVar g n) :=
  Finset.measurable_fun_sum _ fun i _ => hg.comp (measurable_pi_apply i)

theorem sum_int (hi : Integrable g p) (n : ℕ) : Integrable (sumVar g n) (seqLaw p) := by
  apply integrable_finsetSum
  intro i _
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => p) i).integrable_comp_of_integrable hi

theorem avg_step (hf : LipschitzWith 1 f) (hg : Measurable g) (hi : Integrable g p)
    (n : ℕ) (x : ℝ) :
    avg p g f (n+1) x = ∫ t, avg p g f n (x+g t) ∂p := by
  have ha : iIndepFun (fun i z => g (z i)) (seqLaw p) :=
    iIndepFun_infinitePi (X:=fun _ => g) (fun _ => hg)
  have hh := (ha.indepFun_finsetSum_of_notMem
    (fun j => hg.comp (measurable_pi_apply j)) (notMem_range_self (n:=n))).symm
  have hb : IndepFun (fun z => g (z n)) (sumVar g n) (seqLaw p) := by
    rw [show sumVar g n = ∑ j ∈ Finset.range n, (fun z : Scales => g (z j)) by
      funext z; rw [Finset.sum_apply]; rfl]
    exact hh
  have h₁ : Measurable (fun z : Scales => g (z n)) := hg.comp (show Measurable (fun z : Scales => z n) from measurable_pi_apply n)
  have hm : Measurable fun z : ℝ × ℝ => f (x+(z.1+z.2)) := by
    have := hf.continuous
    fun_prop
  have he : (seqLaw p).map (fun z => (g (z n),sumVar g n z)) =
      (p.prod (seqLaw p)).map (fun z => (g z.1,sumVar g n z.2)) := by
    change _ = (p.prod (seqLaw p)).map (Prod.map g (sumVar g n))
    rw [hb.map_prod_eq_prod_map_map h₁.aemeasurable (sum_m hg n).aemeasurable,
      ← Measure.map_prod_map _ _ hg (sum_m hg n)]
    have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => p) n).map_eq
    congr 1
    exact (Measure.map_map hg (measurable_pi_apply n)).symm.trans
      (congrArg (fun P => P.map g) h)
  have h := congrArg (fun P => ∫ z : ℝ × ℝ, f (x+(z.1+z.2)) ∂P) he
  rw [integral_map (h₁.prodMk (sum_m hg n)).aemeasurable hm.aestronglyMeasurable,
    integral_map (show Measurable (fun z : ℝ × Scales => (g z.1,sumVar g n z.2)) from (hg.comp measurable_fst).prodMk ((sum_m hg n).comp measurable_snd)).aemeasurable
      hm.aestronglyMeasurable] at h
  refine Eq.trans ?_ (h.trans (split_avg hf hi (sum_int hi n) x))
  unfold avg
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp [sumVar,sum_range_succ,add_comm]

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

open SequenceLaw

def noise (a z : ℝ) := a*z
def radius (a : ℝ) (n : ℕ) := a * √((n:ℝ)/2)

theorem radius_sq (a : ℝ) (n : ℕ) : radius a n ^2 = a^2*n/2 := by
  rw [radius,mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem avg_normal (a : ℝ) (n : ℕ) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (x : ℝ) :
    avg std (noise a) f n x = twiceHeat (radius a n) f x := by
  let b := radius a n
  have hN := iid_gaussian_sum (X:=fun i : ℕ => fun z : Scales => z i)
    (fun i => measurable_pi_apply i)
    (iIndepFun_infinitePi (P:=fun _ => std) (X:=fun _ z => z) (fun _ => measurable_id))
    (fun i => (measurePreserving_eval_infinitePi (fun _ => std) i).hasLaw) (Finset.range n)
  have hS := (gaussianReal_const_mul hN a).map_eq
  have hs : sumVar (noise a) n = (fun z : Scales => a *
      (∑ i ∈ Finset.range n, fun z : Scales => z i) z) := by
    ext z
    simp [sumVar,noise,Finset.sum_apply,Finset.mul_sum]
  have h₁ := gaussianReal_const_mul (show HasLaw Prod.fst std (std.prod std) from
    measurePreserving_fst.hasLaw) b
  have h₂ := gaussianReal_const_mul (show HasLaw Prod.snd std (std.prod std) from
    measurePreserving_snd.hasLaw) b
  have hI : IndepFun (fun z : ℝ × ℝ => b*z.1) (fun z => b*z.2) (std.prod std) :=
    indepFun_prod (show Measurable (noise b) by unfold noise; fun_prop)
      (show Measurable (noise b) by unfold noise; fun_prop)
  have hG := gaussianReal_add_gaussianReal_of_indepFun hI h₁ h₂
  have he : (seqLaw std).map (sumVar (noise a) n) =
      (std.prod std).map (fun z => b*z.1 + b*z.2) := by
    rw [hs]
    refine hS.trans (Eq.trans ?_ hG.symm)
    simp only [mul_zero,add_zero,mul_one,Finset.card_range]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add]
    change a^2*(n:ℝ) = b^2+b^2
    rw [show b^2=a^2*n/2 from radius_sq a n]
    ring
  have hi : Integrable (noise b) std :=
    (show Integrable id std from (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).const_mul b
  have hm : Measurable (fun y => f (x+y)) := hf.continuous.measurable.comp
    (show Measurable (fun y => x+y) by fun_prop)
  have hp := congrArg (fun P => ∫ z, f (x+z) ∂P) he
  rw [integral_map (sum_m (show Measurable (noise a) by unfold noise; fun_prop) n).aemeasurable
    hm.aestronglyMeasurable,integral_map (by fun_prop) hm.aestronglyMeasurable] at hp
  exact hp.trans (split_avg hf hi hi x)

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint


theorem normal_centered (a : ℝ) : Centered std (noise a) (a^2) := by
  have h (n : ℕ) : Integrable (fun x => |x|^n) std :=
    (memLp_id_gaussianReal' (n:ENNReal) (by simp)).integrable_norm_pow' (p:=n)
  have h₁ : Integrable id std := (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have h₂ : Integrable (fun x => x^2) std := by simpa [sq_abs] using h 2
  have he := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at he
  simp only [integral_id_gaussianReal,sub_zero,NNReal.coe_one] at he
  constructor
  · exact h₁.const_mul a
  · simpa only [noise,mul_pow] using h₂.const_mul (a^2)
  · simpa only [noise,abs_mul,mul_pow] using (h 3).const_mul (|a|^3)
  · change (∫ z, a*z ∂gaussianReal 0 1) = 0
    rw [integral_const_mul,integral_id_gaussianReal,mul_zero]
  · simp only [noise,mul_pow,integral_const_mul,std,he,mul_one]

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

theorem log_step {n : ℕ} (hn : 1 ≤ n) :
    1/(n:ℝ) ≤ 2*(log ((n:ℝ)+1) - log n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 < (n:ℝ) := by linarith
  have h := log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  have hu : 1/(n:ℝ) ≤ 2*(1-(n:ℝ)/(n+1)) := by
    field_simp
    linarith
  linarith

theorem budget_log {l n : ℕ} (hn : 1 ≤ n) (hl : n ≤ pieceLength l)
    {K : ℝ} (hk : 0 ≤ K) :
    K*(1+log n) ≤ Endpoint.budget (2*K) l := by
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : log n ≤ log (2 * (2:ℝ)^((l:ℝ)*(17/20))) :=
    log_le_log h₀ ((Nat.cast_le.mpr hl).trans (piece_length_bounds l).2)
  rw [log_mul (by norm_num) (by positivity),Real.log_rpow (by norm_num)] at h
  have hu : 1 + log n ≤ 2*((l:ℝ)+1) := by
    nlinarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),Nat.cast_nonneg (α:=ℝ) l]
  unfold Endpoint.budget
  refine (mul_le_mul_of_nonneg_left hu hk).trans ?_
  rw [← mul_assoc,mul_comm K 2]
  exact le_mul_of_one_le_right (by positivity) (one_le_rpow (by norm_num) (by positivity))

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

variable {p : Measure ℝ} [IsProbabilityMeasure p] {g f : ℝ → ℝ} {a : ℝ}

def price (p : Measure ℝ) (g : ℝ → ℝ) (a : ℝ) :=
  (mass:ℝ)^2 * 2 / a^2 * (moment p g + moment std (noise a))

theorem local_estimate (ha : a ≠ 0) (hx : Centered p g (a^2))
    (hf : LipschitzWith 1 f) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |(∫ z, avg std (noise a) f n (x+g z) ∂p) -
     (∫ z, avg std (noise a) f n (x+noise a z) ∂std)| ≤ price p g a / n := by
  simp_rw [avg_normal a n hf]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : radius a n ≠ 0 := by
    unfold radius
    exact mul_ne_zero ha (by positivity)
  refine (matched hx (normal_centered a) hf hb x).trans (le_of_eq ?_)
  rw [radius_sq,price]
  ring

theorem base_estimate (hm : Measurable g) (hi : Integrable g p) (hf : LipschitzWith 1 f) (x : ℝ) :
    |avg p g f 1 x - f x| ≤ ∫ z, |g z| ∂p := by
  have he : avg p g f 1 x = ∫ z, f (x+g z) ∂p := by
    have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => p) 0)
    have hc : Measurable (fun z => f (x+g z)) :=
      hf.continuous.measurable.comp (measurable_const.add hm)
    simpa [avg,sumVar,seqLaw] using
      SequenceLaw.pull_mean h hc.aestronglyMeasurable
  rw [he]
  have hi' := composition hf ((integrable_const x).add hi)
  have he' : (∫ z, f (x+g z) ∂p) - f x = ∫ z, (f (x+g z) - f x) ∂p := by
    rw [integral_sub (show Integrable (fun z => f (x+g z)) p from hi') (integrable_const _)]
    simp
  rw [he',← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi.abs
  filter_upwards with z
  simpa [Real.dist_eq] using hf.dist_le_mul (x+g z) x

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

variable {p : Measure ℝ} [IsProbabilityMeasure p] {g f : ℝ → ℝ} {a : ℝ}

theorem step_estimate (ha : a ≠ 0) (hm : Measurable g) (hx : Centered p g (a^2))
    (hf : LipschitzWith 1 f) {n : ℕ} (hn : 1 ≤ n)
    {B : ℝ} (h : ∀ x, avg p g f n x - avg std (noise a) f n x ≤ B) (x : ℝ) :
    avg p g f (n+1) x - avg std (noise a) f (n+1) x ≤ B + price p g a / n := by
  have hy := (normal_centered a).int₁
  rw [avg_step hf hm hx.int₁,avg_step hf (show Measurable (noise a) by unfold noise; fun_prop) hy]
  have hu : (∫ z, avg p g f n (x+g z) ∂p) -
      (∫ z, avg std (noise a) f n (x+g z) ∂p) ≤ B := by
    have h₁ : Integrable (fun z => avg p g f n (x+g z)) p :=
      outer_int hf hx.int₁ (sum_int hx.int₁ n) x
    have h₂ : Integrable (fun z => avg std (noise a) f n (x+g z)) p :=
      outer_int hf hx.int₁ (sum_int hy n) x
    rw [← integral_sub h₁ h₂]
    exact (integral_mono (h₁.sub h₂) (integrable_const B) (fun z => h (x+g z))).trans
      (by simp)
  have hv := (abs_le.mp (local_estimate ha hx hf hn x)).2
  exact (sub_le_iff_le_add.mpr (by linarith))

theorem global_estimate (ha : a ≠ 0) (hm : Measurable g) (hx : Centered p g (a^2))
    (hf : LipschitzWith 1 f) {C : ℝ}
    (hbase : (∫ z, |g z| ∂p) + (∫ z, |noise a z| ∂std) ≤ C)
    (hc : 2 * price p g a ≤ C) (hc₀ : 1 ≤ C)
    (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    avg p g f n x - avg std (noise a) f n x ≤ C * (1 + log n) := by
  induction n,hn using Nat.le_induction generalizing x with
  | base =>
    have h₁ := (abs_le.mp (base_estimate hm hx.int₁ hf x)).2
    have h₂ := (abs_le.mp (base_estimate (show Measurable (noise a) by unfold noise; fun_prop)
      (normal_centered a).int₁ hf x)).1
    rw [Nat.cast_one,log_one]
    linarith
  | succ n hn ih =>
    refine (step_estimate ha hm hx hf hn ih x).trans ?_
    rw [Nat.cast_succ]
    have h₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1/(n:ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (log_step hn) (show 0 ≤ C by linarith)
    rw [mul_one_div,mul_one_div,mul_div_assoc] at h₁
    rw [mul_one_div] at h₂
    linarith

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

open Transport
variable {p : Measure ℝ} [IsProbabilityMeasure p] {m a : ℝ}
def centered (m x : ℝ) := x - m

theorem zero_sum (h : Centered p (centered m) 0) (n : ℕ) :
    ∀ᵐ z ∂seqLaw p, total m n z = 0 := by
  have he : ∀ᵐ x ∂p, (centered m x)^2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h.int₂).mp h.variance
  have hf : ∀ i : ℕ, ∀ᵐ z ∂seqLaw p, (centered m (z i))^2 = 0 :=
    fun i => (measurePreserving_eval_infinitePi (fun _ => p) i).quasiMeasurePreserving.ae he
  filter_upwards [ae_all_iff.mpr hf] with z hz
  exact Finset.sum_eq_zero fun i _ => sq_eq_zero_iff.mp (hz i)

theorem dual_zero (h : Centered p (centered m) 0) : Dual p m 0 2 := by
  intro l n _ f _ hf
  have he : (∫ z, f (total m n z) ∂seqLaw p) = 0 := by
    have he' : (fun z => f (total m n z)) =ᵐ[seqLaw p] fun _ => (0:ℝ) := by
      filter_upwards [zero_sum h n] with z hz
      rw [hz,hf]
    rw [integral_congr_ae he',integral_zero]
  rw [he]
  simp only [normalTotal,zero_mul,hf,integral_zero,sub_zero,Endpoint.budget]
  positivity

theorem centered_law {u v : ℝ} (hb : ∀ᵐ x ∂p, x ∈ Icc u v) (hm : (∫ x, x ∂p) = m)
    (ha : (∫ x, (x-m)^2 ∂p) = a^2) :
    Integrable id p ∧ Centered p (centered m) (a^2) := by
  let B := max |u| |v|
  have hh : ∀ᵐ x ∂p, ‖id x‖ ≤ B := by
    filter_upwards [hb] with x hx
    exact abs_le.mpr ⟨(neg_le.mpr ((neg_le_abs u).trans (le_max_left _ _))).trans hx.1,
      hx.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hi : Integrable id p := (integrable_const B).mono' measurable_id.aestronglyMeasurable hh
  have hl (n : ℕ) : Integrable (fun x => |centered m x|^n) p := by
    apply (integrable_const ((B+|m|)^n)).mono' (by unfold centered; fun_prop)
    filter_upwards [hh] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub x m).trans (add_le_add_left hx _)) n
  refine ⟨hi,hi.sub (integrable_const _),?_,hl 3,?_,ha⟩
  · simpa only [sq_abs] using hl 2
  change (∫ x, id x - m ∂p) = 0
  rw [integral_sub hi (integrable_const _)]
  simp [hm]

end Irregular.Heat
end
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
noncomputable section
namespace Irregular.Heat
open scoped Classical Topology
open Endpoint

open Transport
variable {p : Measure ℝ} [IsProbabilityMeasure p] {m a : ℝ}

theorem bounded_dual (h : Centered p (centered m) (a^2)) :
    ∃ K, 2 ≤ K ∧ Dual p m a K := by
  by_cases ha : a = 0
  · subst a
    rw [zero_pow (by decide : 2 ≠ 0)] at h
    exact ⟨2,le_rfl,dual_zero h⟩
  let D := (∫ z, |centered m z| ∂p) + (∫ z, |noise a z| ∂std)
  let C := max (max 1 D) (2*price p (centered m) a)
  have hc : 1 ≤ C := (le_max_left _ D).trans (le_max_left _ _)
  have hd : D ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hp : 2*price p (centered m) a ≤ C := le_max_right _ _
  refine ⟨2*C,by linarith,?_⟩
  intro l n hn f hf hz
  have hc' : 0 ≤ C := by linarith
  by_cases hn' : n = 0
  · subst n
    simp [total,normalTotal,hz,Endpoint.budget]
    positivity
  have ht : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn'
  have hi := global_estimate ha (show Measurable (centered m) by unfold centered; fun_prop)
    h hf hd hp hc n ht 0
  have he : sumVar (noise a) n = normalTotal a n := by
    ext z
    simp [sumVar,normalTotal,noise,Finset.mul_sum]
  simp only [avg,zero_add,he] at hi
  exact hi.trans (budget_log ht hn hc')

theorem bounded_estimate {u v : ℝ} (hb : ∀ᵐ x ∂p, x ∈ Icc u v) (hm : (∫ x, x ∂p) = m)
    (ha : (∫ x, (x-m)^2 ∂p) = a^2) : ∃ K, 2 ≤ K ∧ Estimate p m a K := by
  obtain ⟨hi,h⟩ := centered_law hb hm ha
  obtain ⟨K,hK,he⟩ := bounded_dual h
  exact ⟨K,hK,dual_to_estimate hi he⟩

end Irregular.Heat
end
end

section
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
variable {B : Type*} [MeasurableSpace B]
open SequenceLaw

open Endpoint
variable [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] [StandardBorelSpace I]

set_option maxHeartbeats 1500000 in
theorem physical_convergence {r : Resets} (hr : e.r = sparseResets r)
    (hB : 0 ≤ e.B) (hfee : ∀ j, 0 ≤ e.r.g j)
    (hμ : ∀ᵐ u ∂μ₀, u ∈ Set.Icc (-(e.B-e.l.H)) (e.B-e.l.H))
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (hinfo : (∫ t, t ∂infoLaw e.b (weights e.b)) = m₀)
    (hvar : (∫ x, (log x - χ)^2 ∂m) = σ^2)
    (hdisp : (∫ y, (y-m₀)^2 ∂infoLaw e.b (weights e.b)) = v)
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
  have hz : MeasurePreserving log m (m.map log) := ⟨measurable_log,rfl⟩
  have hμ' : (∫ t, t ∂m.map log) = χ :=
    (pull_mean hz (g:=id) measurable_id.aestronglyMeasurable).symm.trans hmean.symm
  have hb : ∀ᵐ y ∂m.map log, y ∈ Set.Icc (-e.l.H-1) (e.l.H+1) := by
    simp only [Set.mem_Icc]
    rw [ae_map_iff (measurable_log.aemeasurable) measurableSet_Icc]
    filter_upwards [e.l.positive] with t ht
    obtain ⟨hl,hu⟩ := abs_le.mp ht.2
    exact ⟨by linarith,by linarith⟩
  have h₁ : (∫ y, (y-χ)^2 ∂m.map log) = σ^2 := by
    rw [integral_map measurable_log.aemeasurable (by fun_prop)]
    exact hvar
  obtain ⟨K₁,hk₁,hx⟩ := Heat.bounded_estimate hb hμ' h₁
  obtain ⟨c,hc⟩ := (Set.finite_range (fun x => |info e.b x|)).bddAbove
  have hb' : ∀ᵐ y ∂infoLaw e.b (weights e.b), y ∈ Set.Icc (-|c|-1) (|c|+1) := by
    unfold infoLaw
    simp only [Set.mem_Icc]
    rw [ae_map_iff (measurable_of_countable (info e.b)).aemeasurable measurableSet_Icc]
    filter_upwards with x
    have hu : |info e.b x| ≤ c := hc (Set.mem_range_self x)
    obtain ⟨hl,hr'⟩ := abs_le.mp (hu.trans (le_abs_self _))
    exact ⟨by linarith,by linarith⟩
  have hv : 0 ≤ v := hdisp ▸ integral_nonneg (fun _ => sq_nonneg _)
  have h₂ : (∫ y, (y-m₀)^2 ∂infoLaw e.b (weights e.b)) = (√v)^2 := by
    rw [Real.sq_sqrt hv,hdisp]
  obtain ⟨K₂,hk₂,hy⟩ := Heat.bounded_estimate hb' hinfo h₂
  exact e.sum_reduction μ₀ hr hB hfee hμ m₀ v χ hσ hmean hinfo hk₁ hk₂ hx hy hγ hM hupper
    hd hχ hg' hsum ν f hf hside

end RowModel
end Irregular
end
end

section
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Irregular.SequenceLaw

variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [Nonempty Ω] [StandardBorelSpace Ω] [StandardBorelSpace D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure D} [IsProbabilityMeasure ν]

theorem image_full {f : Ω → D} (hf : MeasurePreserving f μ ν)
    {P : D → Prop} (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂ν, P y := by
  let R := μ.map (fun x => (f x,x))
  have hm : Measurable (fun x => (f x,x)) := hf.measurable.prodMk measurable_id
  have hR : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    inferInstance
  have h₁ : R.fst = ν := by
    change R.map Prod.fst = ν
    rw [show R = _ from (rfl : R = μ.map (fun x => (f x,x))),Measure.map_map measurable_fst hm]
    exact hf.map_eq
  have h₂ : MeasurePreserving Prod.snd R μ := by
    refine ⟨measurable_snd,?_⟩
    unfold R
    rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id
  have he : ∀ᵐ z ∂R, z.1 = f z.2 := by
    refine (ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_fst
      (hf.measurable.comp measurable_snd))).mpr ?_
    exact ae_of_all _ (fun _ => rfl)
  have hh : ∀ᵐ z ∂R, P z.1 := by
    filter_upwards [he,h₂.quasiMeasurePreserving.ae h] with z hz hy
    rw [hz]
    exact hy
  rw [← R.disintegrate R.condKernel,h₁] at hh
  filter_upwards [Measure.ae_ae_of_ae_compProd hh] with y hy
  exact hy.exists.choose_spec

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Irregular.SequenceLaw

variable {Ω D Y : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace Y]
    [Nonempty Ω] [StandardBorelSpace Ω] [StandardBorelSpace D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure D} [IsProbabilityMeasure ν]

theorem fiber_full {f : Ω → D} (hf : MeasurePreserving f μ ν)
    {g : Ω → Y} (hg : Measurable g) :
    ∃ K : Kernel D Ω, IsMarkovKernel K ∧
      ν ⊗ₘ K.map g = μ.map (fun x => (f x,g x)) ∧
      (∀ᵐ y ∂ν, ∀ᵐ x ∂K y, f x = y) ∧
      (∀ P : Ω → Prop, (∀ᵐ x ∂μ, P x) → ∀ᵐ y ∂ν, ∀ᵐ x ∂K y, P x) := by
  let R := μ.map (fun x => (f x,x))
  have hm : Measurable (fun x => (f x,x)) := hf.measurable.prodMk measurable_id
  have hR : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    inferInstance
  have h₁ : R.fst = ν := by
    change R.map Prod.fst = ν
    unfold R
    rw [Measure.map_map measurable_fst hm]
    exact hf.map_eq
  have h₂ : MeasurePreserving Prod.snd R μ := by
    refine ⟨measurable_snd,?_⟩
    unfold R
    rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id
  have hd : ν ⊗ₘ R.condKernel = R := h₁ ▸ R.disintegrate R.condKernel
  refine ⟨R.condKernel,inferInstance,?_,?_,?_⟩
  · rw [Measure.compProd_map hg,hd]
    unfold R
    rw [Measure.map_map (measurable_id.prodMap hg) hm]
    rfl
  · have he : ∀ᵐ z ∂R, f z.2 = z.1 := by
      refine (ae_map_iff hm.aemeasurable (measurableSet_eq_fun
        (hf.measurable.comp measurable_snd) measurable_fst)).mpr ?_
      exact ae_of_all _ (fun _ => rfl)
    rw [← hd] at he
    exact Measure.ae_ae_of_ae_compProd he
  intro P h
  have hh : ∀ᵐ z ∂R, P z.2 := h₂.quasiMeasurePreserving.ae h
  rw [← hd] at hh
  exact Measure.ae_ae_of_ae_compProd hh

end Irregular.SequenceLaw
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Rows
open scoped Classical
open SequenceLaw FilterChain RowModel
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

abbrev Physical (A : Type*) := (Scales × ℝ) × Letters A
def actual (j : ℕ) (z : Physical A) :=
  log (b.ratio (productPhase z.1.1 z.1.2 j) (z.2 j))
def multiplier (j : ℕ) (z : Physical A) := log (z.1.1 j)

def crossings (r : Resets) (z : Physical A) :=
  ∀ V : ℕ → ℝ, (∃ D : ℝ, 0 ≤ D ∧ ∀ t, V t ≤ maskedSum multiplier Set.univ z t+D) →
    ∀ a : ℕ, ∃ᶠ u in cofinite,
      trimmedTicket r O (maskedSum b.actual O z) V (r.s a) u

set_option maxHeartbeats 2000000 in
include l in
theorem score_crossings (r : Resets) (hq : ∀ j ∈ O, q j = b.ref)
    {B : ℝ} (hw : ∀ᵐ w ∂μ₀, -B ≤ w)
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (R : Measure ScoreSpace) [IsProbabilityMeasure R]
    (hr₁ : MeasurePreserving Prod.fst R
      ((Measure.infinitePi fun _ : ℕ => m.map log).prod
        (Measure.infinitePi fun _ : ℕ => infoLaw b (weights b))))
    (hr₂ : MeasurePreserving Prod.snd R
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
    (hc : EndpointCoupling R normals letterScore O 0 m₀ (√v))
    (hg : EndpointCoupling R normals scaleScore Set.univ 1 χ σ)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hupper : ∀ y, log (1/b.ref.real {y}) ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hχ : γ < χ) (hg' : ∀ j : ℕ, r.g j ≤ γ*j)
    (hdv : ¬ Summable (maskedMass r O m₀ v χ σ)) :
    ∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq, b.crossings O r z := by
  classical
  have hpos : 0 < ∫ t, log t ∂m := hmean ▸ hγ.trans_lt hχ
  obtain ⟨Q,hQ,hz,hcopy,hem,hs,hL,hU⟩ := output_coupling b O q μ₀ l hq
    hw hpos
  obtain ⟨T,hT,hfst,hjoint⟩ := lift_joint hcopy hr₁
  have hx := hr₂.comp hjoint
  have hi : iIndepFun (fun j => normals j ∘ (fun z => ((fun j => U j z.1,
      fun j => L b j z.1),z.2))) T :=
    pull_iid hx (fun j => measurable_pi_apply j)
      (iIndepFun_infinitePi (X:=fun _ x => x) (fun _ => measurable_id))
  have ha (j : ℕ) := (measurePreserving_eval_infinitePi
    (fun _ : ℕ => gaussianReal 0 1) j).comp hx
  have hs' : Summable (fun j => T.real (Prod.fst ⁻¹' exception b j)) := by
    refine hs.congr (fun j => ?_)
    exact congrArg ENNReal.toReal (hfst.measure_preimage (hem j).nullMeasurableSet).symm
  let Z : Sample I A × Scales → Physical A := fun z => SequenceLaw.observed b O z.1
  let Y := fun j (z : Sample I A × Scales) =>
    if j ∈ O then b.actual j (Z z) else L b j z.1
  have hY (j : ℕ) (_hj : 1 ≤ j) (z : Sample I A × Scales)
      (he : z ∉ Prod.fst ⁻¹' exception b j) : Y j z = L b j z.1 := by
    unfold Y
    split
    next h => exact hL j h z.1 he
    rfl
  have hlim (z : Sample I A × Scales) (j : ℕ) (_hj : 1 ≤ j) (ho : j ∈ O) : Y j z ≤ M := by
    unfold Y
    rw [ite_eq_left ho]
    exact b.log_upper hM hupper _ _
  have h := copied_filter_and_tickets (μ:=T) (fun j => (ha j).measurable) hi
    (fun j => (ha j).hasLaw) r O m₀ v χ hσ Y (fun j z => L b j z.1)
    (fun j z => multiplier j (Z z)) (fun j z => U j z.1)
    (fun j => Prod.fst ⁻¹' exception b j) hs' hY
    (fun j hj z hz' => hU j hj z.1 hz') (pull_endpoint hjoint hc) (pull_endpoint hjoint hg)
    hγ hM hd hχ hg' (ae_of_all _ hlim)
  have : StandardBorelSpace A := by infer_instance
  have : StandardBorelSpace (I → A) := by infer_instance
  apply image_full (show MeasurePreserving Z T _ from hz.comp hfst)
  filter_upwards [h] with z hz'
  have he : maskedSum Y O z = maskedSum b.actual O (Z z) := by
    funext t
    exact sum_congr rfl fun j hj => ite_eq_left (mem_filter.mp hj).2
  unfold crossings
  rw [← he]
  exact hz'.2 hdv

end Irregular.Rows
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Rows
open scoped Classical
open SequenceLaw FilterChain RowModel
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

open Endpoint
set_option maxHeartbeats 2000000 in
include l in
theorem physical_crossings (r : Resets) (hq : ∀ j ∈ O, q j = b.ref)
    {B : ℝ} (hw : ∀ᵐ w ∂μ₀, -B ≤ w)
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (hinfo : (∫ t, t ∂infoLaw b (weights b)) = m₀)
    (hvar : (∫ x, (log x - χ)^2 ∂m) = σ^2)
    (hdisp : (∫ y, (y-m₀)^2 ∂infoLaw b (weights b)) = v)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hupper : ∀ y, log (1/b.ref.real {y}) ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hχ : γ < χ) (hg' : ∀ j : ℕ, r.g j ≤ γ*j)
    (hdv : ¬ Summable (maskedMass r O m₀ v χ σ)) :
    ∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq, b.crossings O r z := by
  classical
  have hz : MeasurePreserving log m (m.map log) := ⟨measurable_log,rfl⟩
  have hμ' : (∫ t, t ∂m.map log) = χ :=
    (pull_mean hz (g:=id) measurable_id.aestronglyMeasurable).symm.trans hmean.symm
  have hb : ∀ᵐ y ∂m.map log, y ∈ Set.Icc (-l.H-1) (l.H+1) := by
    simp only [Set.mem_Icc]
    rw [ae_map_iff (measurable_log.aemeasurable) measurableSet_Icc]
    filter_upwards [l.positive] with t ht
    obtain ⟨hl,hu⟩ := abs_le.mp ht.2
    exact ⟨by linarith,by linarith⟩
  have h₁ : (∫ y, (y-χ)^2 ∂m.map log) = σ^2 := by
    rw [integral_map measurable_log.aemeasurable (by fun_prop)]
    exact hvar
  obtain ⟨K₁,hk₁,hx⟩ := Heat.bounded_estimate hb hμ' h₁
  obtain ⟨c,hc⟩ := (Set.finite_range (fun x => |info b x|)).bddAbove
  have hb' : ∀ᵐ y ∂infoLaw b (weights b), y ∈ Set.Icc (-|c|-1) (|c|+1) := by
    unfold infoLaw
    simp only [Set.mem_Icc]
    rw [ae_map_iff (measurable_of_countable (info b)).aemeasurable measurableSet_Icc]
    filter_upwards with x
    have hu : |info b x| ≤ c := hc (Set.mem_range_self x)
    obtain ⟨hl,hr'⟩ := abs_le.mp (hu.trans (le_abs_self _))
    exact ⟨by linarith,by linarith⟩
  have hv : 0 ≤ v := hdisp ▸ integral_nonneg (fun _ => sq_nonneg _)
  have h₂ : (∫ y, (y-m₀)^2 ∂infoLaw b (weights b)) = (√v)^2 := by
    rw [Real.sq_sqrt hv,hdisp]
  obtain ⟨K₂,hk₂,hy⟩ := Heat.bounded_estimate hb' hinfo h₂
  obtain ⟨sx⟩ := from_estimate hx hk₁ (by linarith [l.H_nonneg]) hb hμ'
  obtain ⟨sy⟩ := from_estimate hy hk₂ (by linarith [abs_nonneg c]) hb' hinfo
  obtain ⟨R,hR,ha,hb,⟨hL⟩,⟨hU⟩⟩ := assemble O sx sy
  exact b.score_crossings O μ₀ l r hq hw m₀ v χ hσ hmean R ha hb hL hU hγ hM hupper
    hd hχ hg' hdv

end Irregular.Rows
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Rows
open scoped Classical
open SequenceLaw FilterChain RowModel
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

open Endpoint
set_option maxHeartbeats 2000000 in
include l in
theorem conditional_crossings (r : Resets) (hq : ∀ j ∈ O, q j = b.ref)
    {B : ℝ} (hw : ∀ᵐ w ∂μ₀, -B ≤ w)
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (hinfo : (∫ t, t ∂infoLaw b (weights b)) = m₀)
    (hvar : (∫ x, (log x - χ)^2 ∂m) = σ^2)
    (hdisp : (∫ y, (y-m₀)^2 ∂infoLaw b (weights b)) = v)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hupper : ∀ y, log (1/b.ref.real {y}) ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hχ : γ < χ) (hg' : ∀ j : ℕ, r.g j ≤ γ*j)
    (hdv : ¬ Summable (maskedMass r O m₀ v χ σ))
    {D : Type*} [MeasurableSpace D] [StandardBorelSpace D]
    {ν : Measure D} [IsProbabilityMeasure ν] {f : Scales → D}
    (hf : MeasurePreserving f (Measure.infinitePi fun _ : ℕ => m) ν) :
    ∃ K : Kernel D (Physical A), IsMarkovKernel K ∧
      ν ⊗ₘ K.map Prod.snd = (b.experiment O q (fun _ => m) μ₀ hq).map (projected f) ∧
      (∀ᵐ w ∂ν, ∀ᵐ z ∂K w, f z.1.1 = w ∧ b.crossings O r z) ∧
      (∀ P : Physical A → Prop,
        (∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq, P z) → ∀ᵐ w ∂ν, ∀ᵐ z ∂K w, P z) := by
  have hc := b.physical_crossings O μ₀ l r hq hw m₀ v χ hσ hmean hinfo hvar hdisp hγ hM
    hupper hd hχ hg' hdv
  have : StandardBorelSpace A := by infer_instance
  obtain ⟨K,hK,ha,hb,he⟩ := fiber_full
    (hf.comp (b.scales O q hq (fun _ => m) μ₀)) measurable_snd
  refine ⟨K,hK,ha,?_,he⟩
  filter_upwards [hb,he _ hc] with w hw₁ hw₂
  exact hw₁.and hw₂

end Irregular.Rows
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

/-- A block, endpoint and nonnegative log slab. -/
abbrev Record := ℕ × ℕ × ℕ

def dates (O : Set ℕ) (m s b t : ℕ) : Finset ℕ :=
  if keepSegment O m s b t then (Ioc (trimStart s b) t).filter (· ∈ O) else ∅

theorem dates_valid {O : Set ℕ} {m s b t j : ℕ} (hj : j ∈ dates O m s b t) :
    m ≤ s ∧ s ≤ j ∧ trimStart s b < j ∧ j ≤ t ∧ j ∈ O := by
  unfold dates at hj
  split at hj
  · rename_i hk
    obtain ⟨ha,ho⟩ := mem_filter.mp hj
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    refine ⟨hk.1,?_,hl,hu,ho⟩
    unfold trimStart at hl
    omega
  · simp at hj

theorem dates_sum {Ω : Type*} (Y : ℕ → Ω → ℝ) (O : Set ℕ) (ω : Ω)
    (m s b t : ℕ) (hb : 0 < b) :
    ∑ j ∈ dates O m s b t, Y j ω = trimmed O (maskedSum Y O ω) m s b t := by
  unfold dates trimmed
  split
  · rename_i h
    simpa only [zero_mul,sub_zero] using
      (masked_increment Y O ω 0 (keepSegment_lt h hb).le).symm
  · simp

def used (r : Resets) (O : Set ℕ) (m n : ℕ) (e : Record) (L : List Record) :=
  dates O m (r.s e.1) (2^n) e.2.1 ∪
    L.toFinset.biUnion fun a => dates O m (r.s a.1) (lastDate r a.1) a.2.1

theorem used_valid {r : Resets} {O : Set ℕ} {m n : ℕ} {e : Record} {L : List Record}
    {j : ℕ} (hj : j ∈ used r O m n e L) : m ≤ j ∧ j ∈ O := by
  rcases mem_union.mp hj with h|h
  · obtain ⟨hm,hs,_,_,ho⟩ := dates_valid h
    exact ⟨hm.trans hs,ho⟩
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
  obtain ⟨hm,hs,_,_,ho⟩ := dates_valid ha
  exact ⟨hm.trans hs,ho⟩

theorem dates_disjoint {r : Resets} {O : Set ℕ} {m b c t u i k : ℕ}
    (hi : i < k) (ht : t ≤ lastDate r i) :
    Disjoint (dates O m (r.s i) b t) (dates O m (r.s k) c u) := by
  refine disjoint_left.mpr ?_
  intro j hj hj'
  exact (block_order r hi).not_ge ((dates_valid hj').2.1.trans
    ((dates_valid hj).2.2.2.1.trans ht))

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

def records (K : Finset ℕ) (v p : ℕ → ℕ) :=
  (K.image fun k => (k,v k,p k)).toList

theorem used_sum {Ω : Type*} (Y : ℕ → Ω → ℝ) (O : Set ℕ) (ω : Ω)
    (m n : ℕ) (r : Resets) (e : Record) (K : Finset ℕ) (v p : ℕ → ℕ)
    (hK : K ⊆ longBlocks r e.1) (hv : ∀ k ∈ K, v k ≤ lastDate r k) :
    ∑ j ∈ used r O m n e (records K v p), Y j ω =
      trimmed O (maskedSum Y O ω) m (r.s e.1) (2^n) e.2.1 +
       ∑ k ∈ K, trimmed O (maskedSum Y O ω) m (r.s k) (lastDate r k) (v k) := by
  let D := fun k => dates O m (r.s k) (lastDate r k) (v k)
  have he : used r O m n e (records K v p) =
      dates O m (r.s e.1) (2^n) e.2.1 ∪ K.biUnion D := by
    ext j
    simp [used,records,D]
  have hd : Disjoint (K.biUnion D) (dates O m (r.s e.1) (2^n) e.2.1) := by
    refine disjoint_left.mpr ?_
    intro j hj hj'
    obtain ⟨k,hk,hj⟩ := mem_biUnion.mp hj
    exact disjoint_left.mp (dates_disjoint (r:=r)
      (mem_range.mp (mem_filter.mp (hK hk)).1) (hv k hk)) hj hj'
  have h : Set.PairwiseDisjoint (K : Set ℕ) D := by
    intro i hi k hk hne
    rcases lt_or_gt_of_ne hne with h'|h'
    · exact dates_disjoint (r:=r) h' (hv i hi)
    · exact (dates_disjoint (r:=r) h' (hv k hk)).symm
  rw [he,sum_union hd.symm,sum_biUnion h,dates_sum Y O ω m _ _ _ (by positivity)]
  congr 1
  exact sum_congr rfl fun k _ =>
    dates_sum Y O ω m _ _ _ ((block_bounds r k).1.trans_le (block_bounds r k).2)

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable {A I κ : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)
    (G : EpochGrid κ) (d : ℕ → Candidate κ → Finset ℕ)
    (phase : ℕ → Candidate κ → ℕ → ℝ)

def tests (hq' : ∀ j ∈ O, q j = b.ref)
    (ho : ∀ n c, ∀ j ∈ d n c, j ∈ O) : LetterGrid G q where
  dates := d
  factor := fun n c j => b.ratio (phase n c j)
  nn := fun _ _ _ _ _ => b.nonneg _
  intg := fun _ _ _ _ _ => Integrable.of_finite
  mean := by
    intro n c _ j hj
    rw [hq' j (ho n c j hj), b.mean]

include hq in
theorem phase_separation (ho : ∀ n c, ∀ j ∈ d n c, j ∈ O)
    (μ : Measure (Physical A)) (m : ℕ)
    (hd : ∀ n c, ∀ j ∈ d n c, m ≤ j)
    (hp : ∀ᵐ z ∂μ, ∀ j, 0 < b.factor O z.1 j (z.2 j))
    (hw : ∀ᵐ z ∂μ, ∃ᶠ n in atTop, ∃ c ∈ candidates G n,
      (∀ j ∈ d n c, b.row (phase n c j) = b.row (productPhase z.1.1 z.1.2 j)) ∧
      testPenalty G n c ≤ ∑ j ∈ d n c, b.actual j z) :
    (Measure.infinitePi q).map (dropLetters m) ⟂ₘ (μ.map Prod.snd).map (dropLetters m) := by
  refine letter_grid_separation (tests b O G d phase hq ho) μ Prod.snd measurable_snd m
    (Eventually.of_forall fun n c _ => hd n c) ?_
  filter_upwards [hp,hw] with z hz hw'
  apply hw'.mono
  rintro n ⟨c,hc,he,ht⟩
  have hrat (j : ℕ) (hj : j ∈ d n c) :
      b.ratio (phase n c j) = b.ratio (productPhase z.1.1 z.1.2 j) := by
    funext y
    rw [ratio,ratio,he j hj]
  refine ⟨c,hc,?_,ht.trans ?_⟩
  · intro j hj
    change 0 < b.ratio (phase n c j) (z.2 j)
    rw [hrat j hj]
    simpa only [Rows.factor,Rows.step,ite_eq_left (ho n c j hj)] using hz j
  · exact le_of_eq (sum_congr rfl fun j hj => by
      change b.actual j z = log (b.ratio (phase n c j) (z.2 j))
      rw [hrat j hj]; rfl)

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

abbrev Code := Record × List Record

def words (D : Finset Record) : ℕ → Finset (List Record)
  | 0 => {[]}
  | k+1 => insert [] ((D ×ˢ words D k).image fun t => t.1 :: t.2)

theorem words_iff (D : Finset Record) (L : List Record) (k : ℕ) :
    L ∈ words D k ↔ L.length ≤ k ∧ ∀ a ∈ L, a ∈ D := by
  induction k generalizing L with
  | zero => cases L <;> simp [words]
  | succ k ih =>
    cases L with
    | nil => simp [words]
    | cons x L =>
      simp only [words,mem_insert,mem_image,mem_product,Prod.exists,List.cons.injEq,
        List.cons_ne_nil,false_or,List.length_cons,Nat.succ_le_succ_iff,List.forall_mem_cons]
      rcases x with ⟨a,b,c⟩
      simp [ih,and_left_comm,and_comm]

theorem words_card (D : Finset Record) (k : ℕ) :
    (words D k).card ≤ (D.card+1)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words,pow_succ,mul_add,mul_one,mul_comm _ D.card]
    refine (card_insert_le _ _).trans (Nat.add_le_add ?_ (by exact Nat.one_le_pow _ _ (by omega)))
    exact card_image_le.trans ((card_product _ _).le.trans (Nat.mul_le_mul_left _ ih))

def alphabet (H n : ℕ) : Finset Record :=
  let S := range ((H+1)*2^n)
  S ×ˢ S ×ˢ S

def codes (H J n : ℕ) : Finset Code :=
  alphabet H n ×ˢ words (alphabet H n) (J*(n+1))

theorem codes_card (H J n : ℕ) :
    (codes H J n).card ≤ ((H+1)*2^n+1)^(3*((J+1)*(n+1))) := by
  have ha : (alphabet H n).card = ((H+1)*2^n)^3 := by
    simp [alphabet,card_product]; ring
  have hc : (alphabet H n).card+1 ≤ ((H+1)*2^n+1)^3 := by
    rw [ha]
    generalize (H+1)*2^n = t
    rw [show (t+1)^3 = t^3+1+(3*t^2+3*t) by ring]
    exact Nat.le_add_right _ _
  rw [codes,card_product,pow_mul]
  refine (Nat.mul_le_mul (Nat.le_succ _ |>.trans hc)
    ((words_card _ _).trans (Nat.pow_le_pow_left hc _))).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by positivity) (by nlinarith)

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

def width (P T p : ℝ) := T^(-P)*exp (-p)
def digit (P T p x : ℝ) := ⌊x / width P T p⌋

theorem digit_error {T : ℝ} (hT : 0 < T) (P p x : ℝ) :
    0 ≤ x - (digit P T p x : ℝ)*width P T p ∧
    x - (digit P T p x : ℝ)*width P T p < width P T p := by
  have hw : 0 < width P T p := by unfold width; positivity
  have h₁ := (le_div_iff₀ hw).mp (Int.floor_le (x/width P T p))
  have h₂ := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (x/width P T p))
  unfold digit
  constructor <;> linarith

def box (P T p R : ℝ) :=
  (Icc (digit P T p (-R)) (digit P T p R)).filter
    fun k : ℤ => |(k:ℝ)*width P T p| ≤ R+width P T p

theorem digit_mem {T R x : ℝ} (hT : 0 < T) (P p : ℝ) (hx : |x| ≤ R) :
    digit P T p x ∈ box P T p R := by
  have hw : 0 < width P T p := by unfold width; positivity
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  obtain ⟨ha,hb⟩ := digit_error hT P p x
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Int.floor_mono (div_le_div_of_nonneg_right hl hw.le),
      Int.floor_mono (div_le_div_of_nonneg_right hu hw.le)⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

def step (P C T p G : ℝ) : MeshStep where
  b := T
  p := p
  G := G
  center := fun _ => 0
  grid := fun _ => box P T p (C*T*exp (-G))

theorem step_bound {T : ℝ} (hT : 1 ≤ T) (P C p G : ℝ) :
    validMesh P T C [step P C T p G] := by
  intro s hs
  obtain rfl := List.mem_singleton.mp hs
  refine ⟨hT,show T ≤ 2*T by linarith,?_⟩
  intro l k hk
  simp only [step,box,mem_filter] at hk
  simpa only [step,sub_zero,width] using hk.2

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

def allowance (H J : ℕ) := 3*((J:ℝ)+1)*(H+2)

theorem codes_exp (H J n : ℕ) :
    ((codes H J n).card:ℝ) ≤ exp (allowance H J*((n:ℝ)+1)^2) := by
  have h2 : (2:ℝ)^n ≤ exp (n:ℝ) := by
    have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h n
  have h1 : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hb : ((H:ℝ)+1)*2^n+1 ≤ exp (((H:ℝ)+2)*((n:ℝ)+1)) := by
    calc
      _ ≤ ((H:ℝ)+2)*2^n := by linarith
      _ ≤ exp ((H:ℝ)+2)*exp (n:ℝ) :=
        mul_le_mul (by linarith [add_one_le_exp ((H:ℝ)+2)]) h2 (by positivity) (by positivity)
      _ ≤ _ := by rw [← exp_add,exp_le_exp]; nlinarith
  refine (Nat.cast_le (α:=ℝ) |>.mpr (codes_card H J n)).trans ?_
  push_cast
  refine (pow_le_pow_left₀ (by positivity) hb _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  unfold allowance
  exact le_of_eq (by ring)

theorem long_limit (r : Resets) {J : ℕ} (hJ : 4/r.δ ≤ (J:ℝ)) {k n : ℕ}
    (hs : r.s k ≤ 2*2^n) : (longBlocks r k).card ≤ J*(n+1) := by
  have hd := r.pos
  have h2 : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hh : (r.s k:ℝ) ≤ 2*2^n := by exact_mod_cast hs
  have he : 2+(r.s k:ℝ) ≤ (2:ℝ)^(n+2) := by rw [pow_add]; linarith
  have hl := log_le_log (by positivity) he
  rw [log_pow] at hl
  push_cast at hl
  have hl' : log (2+(r.s k:ℝ)) ≤ 2*((n:ℝ)+1) :=
    hl.trans (by nlinarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
  have ht := (long_card_log r k).trans (mul_le_mul_of_nonneg_left hl' (by positivity))
  have hu := mul_le_mul_of_nonneg_right hJ (show 0 ≤ (n:ℝ)+1 by positivity)
  exact_mod_cast (show ((longBlocks r k).card:ℝ) ≤ J*((n:ℝ)+1) by
    refine ht.trans (le_trans ?_ hu)
    exact le_of_eq (by ring))

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

structure Budget where
  P : ℝ
  C : ℝ
  H : ℕ
  J : ℕ
  hp : 0 ≤ P
  hc : 0 ≤ C

def precision (r : Resets) (a : Record) : ℝ := min (a.2.2:ℝ) (r.g (lastDate r a.1+1))

def steps (r : Resets) (B : Budget) (n : ℕ) (c : Code) :=
  step B.P B.C (2^n) c.1.2.2 0 ::
    c.2.map (fun a => step B.P B.C (2^n) a.2.2 (precision r a))

def grid (r : Resets) (B : Budget) : EpochGrid Code where
  P := B.P
  C := B.C
  A := allowance B.H B.J
  hp := B.hp
  hc := B.hc
  choices := codes B.H B.J
  steps := steps r B
  count := codes_exp B.H B.J
  length := by
    intro n c hc
    have hu := ((words_iff _ _ _).mp (mem_product.mp hc).2).1
    have ht : (c.2.length:ℝ) ≤ B.J*((n:ℝ)+1) := by exact_mod_cast hu
    simp only [steps,List.length_cons,List.length_map,Nat.cast_add,Nat.cast_one]
    refine (add_le_add_left ht 1).trans ?_
    have ha : (B.J:ℝ)+1 ≤ allowance B.H B.J := by unfold allowance; nlinarith
    exact le_trans (by nlinarith : (B.J:ℝ)*((n:ℝ)+1)+1 ≤ ((B.J:ℝ)+1)*((n:ℝ)+1))
      (mul_le_mul_of_nonneg_right ha (by positivity))
  valid := by
    intro n c _ s hs
    have ht : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    rcases List.mem_cons.mp hs with h|h
    · subst s
      exact step_bound ht _ _ _ _ _ List.mem_cons_self
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact step_bound ht _ _ _ _ _ List.mem_cons_self

theorem grid_tax (r : Resets) (B : Budget) (n : ℕ) (e : Record)
    (K : Finset ℕ) (v p : ℕ → ℕ) :
    meshTax ((grid r B).steps n (e,records K v p)) =
      (e.2.2:ℝ) + ∑ k ∈ K, max ((p k:ℝ) - r.g (lastDate r k+1)) 0 := by
  simp only [grid,steps,meshTax,records,List.map_cons,List.sum_cons,List.map_map,
    Finset.sum_map_toList,step,sub_zero,max_eq_left (Nat.cast_nonneg _)]
  rw [sum_image]
  · congr 1
    apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply,precision]
    rcases le_total (p i:ℝ) (r.g (lastDate r i+1)) with h|h
    · rw [min_eq_left h,sub_self,max_self,max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h]
  · exact fun i _ j _ h => congrArg Prod.fst h

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable (B : Budget) (n : ℕ)

def bit (a : Record) (x : ℝ) := digit B.P (2^n) a.2.2 x

def value (a : Record) (k : ℤ) := (k:ℝ) * width B.P (2^n) a.2.2

def center (e : Record) (D : ℕ → ℝ) := value B n e (bit B n e (D e.2.1))

def offset (e : Record) (D : ℕ → ℝ) (a : Record) :=
  bit B n a (D a.2.1 - center B n e D)

def encode (e : Record) (L : List Record) (D : ℕ → ℝ) : Candidate Code :=
  ⟨(e,L), bit B n e (D e.2.1) :: L.map (offset B n e D)⟩

theorem offset_mem (r : Resets) (e : Record) (L : List Record) (D : ℕ → ℝ)
    (h : ∀ a ∈ L, |D a.2.1 - center B n e D| ≤ B.C*2^n*exp (-precision r a)) :
    L.map (offset B n e D) ∈ meshPaths
      (L.map (fun a => step B.P B.C (2^n) a.2.2 (precision r a))) := by
  induction L with
  | nil => simp [meshPaths]
  | cons a L ih =>
    rw [List.map_cons,List.map_cons,meshPaths]
    refine mem_biUnion.mpr ⟨_,ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      mem_image.mpr ⟨_,?_,rfl⟩⟩
    exact digit_mem (by positivity : (0:ℝ) < 2^n) B.P a.2.2 (h a List.mem_cons_self)

theorem encode_mem (r : Resets) (e : Record) (L : List Record) (D : ℕ → ℝ)
    (hc : (e,L) ∈ codes B.H B.J n) (he : |D e.2.1| ≤ B.C*2^n)
    (h : ∀ a ∈ L, |D a.2.1 - center B n e D| ≤ B.C*2^n*exp (-precision r a)) :
    encode B n e L D ∈ candidates (grid r B) n := by
  refine mem_sigma.mpr ⟨hc,?_⟩
  simp only [encode,grid,steps,meshPaths]
  refine mem_biUnion.mpr ⟨_,offset_mem B n r e L D h,mem_image.mpr ⟨_,?_,rfl⟩⟩
  simp only [bit,step,neg_zero,exp_zero,mul_one]
  exact digit_mem (by positivity) _ _ he

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable (B : Budget) (n : ℕ)

def lookup (L : List Record) (ks : List ℤ) : Record → ℤ :=
  Classical.epsilon fun g : Record → ℤ => L.map g = ks

theorem lookup_map (L : List Record) (f : Record → ℤ) (a : Record) (ha : a ∈ L) :
    lookup L (L.map f) a = f a := by
  have h : L.map (lookup L (L.map f)) = L.map f := Classical.epsilon_spec (p:=fun g : Record → ℤ => L.map g = L.map f) ⟨f,rfl⟩
  suffices ∀ (T : List Record) (g : Record → ℤ), T.map g = T.map f → a ∈ T → g a = f a from
    this L _ h ha
  intro T g
  induction T with
  | nil => simp
  | cons b T ih =>
    intro hm hh
    obtain ⟨h₁,h₂⟩ := List.cons.inj hm
    rcases List.mem_cons.mp hh with rfl|h'
    · exact h₁
    exact ih h₂ h'

def before (r : Resets) (O : Set ℕ) (m j : ℕ) (a : Record) :=
  j ∈ dates O m (r.s a.1) (lastDate r a.1) a.2.1

def decode (r : Resets) (O : Set ℕ) (m : ℕ) (c : Candidate Code) (j : ℕ) : ℝ :=
  let t := value B n c.1.1 (c.2.headD 0)
  if j ∈ dates O m (r.s c.1.1.1) (2^n) c.1.1.2.1 then t else
    let a := Classical.epsilon fun a => a ∈ c.1.2 ∧ before r O m j a
    t + value B n a (lookup c.1.2 c.2.tail a)

theorem decode_spec (r : Resets) (O : Set ℕ) (m : ℕ) (e : Record) (L : List Record)
    (D : ℕ → ℝ) (j : ℕ) (hj : j ∈ used r O m n e L) :
    ∃ a : Record, (a = e ∧ j ∈ dates O m (r.s e.1) (2^n) e.2.1 ∨
        a ∈ L ∧ before r O m j a) ∧
      |D a.2.1 - decode B n r O m (encode B n e L D) j| ≤ width B.P (2^n) a.2.2 := by
  have hT : (0:ℝ) < 2^n := by positivity
  by_cases he : j ∈ dates O m (r.s e.1) (2^n) e.2.1
  · refine ⟨e,Or.inl ⟨rfl,he⟩,?_⟩
    obtain ⟨hl,hu⟩ := digit_error hT B.P e.2.2 (D e.2.1)
    unfold encode decode
    simp only [ite_eq_left he,List.headD_cons,value,bit]
    rw [abs_of_nonneg hl]
    exact hu.le
  obtain ⟨a,ha,hh⟩ := mem_biUnion.mp ((mem_union.mp hj).resolve_left he)
  let u := Classical.epsilon fun a => a ∈ L ∧ before r O m j a
  have hu : u ∈ L ∧ before r O m j u :=
    Classical.epsilon_spec (p:=fun a => a ∈ L ∧ before r O m j a) ⟨a,List.mem_toFinset.mp ha,hh⟩
  refine ⟨u,Or.inr hu,?_⟩
  unfold encode decode
  simp only [ite_eq_right he,List.headD_cons,List.tail_cons]
  change |D u.2.1 - (center B n e D +
    value B n u (lookup L (L.map (offset B n e D)) u))| ≤ _
  rw [lookup_map L _ u hu.1,← sub_sub]
  obtain ⟨hl,hh'⟩ := digit_error hT B.P u.2.2 (D u.2.1 - center B n e D)
  exact (abs_of_nonneg hl).le.trans hh'.le

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

theorem in_alphabet {k t p H n : ℕ} (hH : 2 ≤ H)
    (hk : k ≤ t) (ht : t ≤ 2*2^n) (hp : p ≤ H*2^n) :
    (k,t,p) ∈ alphabet H n := by
  have ha : H*2^n < (H+1)*2^n := by rw [add_mul,one_mul]; exact Nat.lt_add_of_pos_right (by positivity)
  have hc : t < (H+1)*2^n := lt_of_le_of_lt (ht.trans (Nat.mul_le_mul_right _ hH)) ha
  simp only [alphabet,mem_product,mem_range]
  exact ⟨hk.trans_lt hc,hc,hp.trans_lt ha⟩

theorem in_codes (r : Resets) (B : Budget) (n i t : ℕ) (K : Finset ℕ)
    (v p : ℕ → ℕ) (hH : 2 ≤ B.H) (hJ : 4/r.δ ≤ (B.J:ℝ))
    (ht : r.s i ≤ t) (ht' : t ≤ 2*2^n) (hK : K ⊆ longBlocks r i)
    (hv : ∀ k ∈ K, v k ∈ (blockWindow r k).times)
    (hp : ∀ u ≤ 2*2^n, p u ≤ B.H*2^n) :
    ((i,t,p t),records K v (fun k => p (v k))) ∈ codes B.H B.J n := by
  refine mem_product.mpr ⟨in_alphabet hH ((r.mono.id_le i).trans ht) ht' (hp _ ht'),
    (words_iff _ _ _).mpr ⟨?_,?_⟩⟩
  · rw [records,length_toList]
    exact card_image_le.trans ((card_le_card hK).trans (long_limit r hJ (ht.trans ht')))
  intro a ha
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_toList.mp ha)
  obtain ⟨hl,hu⟩ := mem_Icc.mp (hv k hk)
  have hki := mem_range.mp (mem_filter.mp (hK hk)).1
  have hv' := hu.trans ((block_order r hki).le.trans (ht.trans ht'))
  exact in_alphabet hH ((r.mono.id_le k).trans hl) hv' (hp _ hv')

theorem buffer_le (r : Resets) (u : Eligible r) :
    ((2:ℝ)^u.val.1)^(9/20:ℝ)/2 ≤ resetBuffer r u := by
  rw [resetBuffer,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact half_le_self (by positivity)

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable {A I : Type*} [MeasurableSpace A] [Fintype I]

structure Fits (r : Resets) (B : Budget) (b : Rows I A) (R : ℕ → ℝ)
    (z : Physical A) (p : ℕ → ℕ) (D : ℕ → ℝ) (a : ℕ) : Prop where
  height : ∀ n t : ℕ, t ≤ 2*2^n → p t ≤ B.H*2^n
  terminal : ∀ n t : ℕ, t ≤ 2*2^n → |D t| ≤ B.C*2^n
  earlier : ∀ n i t k u : ℕ, r.s i ≤ t → t ≤ 2*2^n → k < i →
    r.s a ≤ r.s k → u ∈ (blockWindow r k).times →
    |D u - center B n (i,t,p t) D| ≤ B.C*2^n*exp (-precision r (k,u,p u))
  stable : ∀ n k u j : ℕ, r.s a ≤ r.s k → r.s k ≤ j → j ≤ u → u ≤ lastDate r k →
    u ≤ 2*2^n → ∀ x : ℝ, |D u - x| ≤ width B.P (2^n) (p u) →
      b.row (exp (R j+x)) = b.row (productPhase z.1.1 z.1.2 j)

def selected (r : Resets) (O : Set ℕ) (m n : ℕ) (c : Candidate Code) :=
  used r O m n c.1.1 c.1.2

def predict (r : Resets) (B : Budget) (O : Set ℕ) (m : ℕ)
    (R : ℕ → ℝ) (n : ℕ) (c : Candidate Code) (j : ℕ) :=
  exp (R j + decode B n r O m c j)

variable {r : Resets} {B : Budget} {b : Rows I A} {R : ℕ → ℝ}
    {z : Physical A} {p : ℕ → ℕ} {D : ℕ → ℝ} {a : ℕ}

theorem match_rows (fit : Fits r B b R z p D a) (O : Set ℕ) (m n i t : ℕ) (K : Finset ℕ)
    (v : ℕ → ℕ) (ha : a ≤ i) (ht : t ∈ (blockWindow r i).times) (ht' : t ≤ 2*2^n)
    (hK : K ⊆ longBlocks r i) (hv : ∀ k ∈ K, v k ∈ (blockWindow r k).times ∧ r.s a ≤ r.s k)
    (j : ℕ) (hj : j ∈ used r O m n (i,t,p t) (records K v fun k => p (v k))) :
    b.row (predict r B O m R n (encode B n (i,t,p t) (records K v fun k => p (v k)) D) j) =
      b.row (productPhase z.1.1 z.1.2 j) := by
  obtain ⟨w,hw,hd⟩ := decode_spec B n r O m _ _ D j hj
  rcases hw with ⟨rfl,hj'⟩|⟨hw,hj'⟩
  · obtain ⟨_,hl,_,hu,_⟩ := dates_valid hj'
    exact fit.stable n i t j (r.mono.monotone ha) hl hu (mem_Icc.mp ht).2 ht' _ hd
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_toList.mp hw)
  obtain ⟨_,hl,_,hu,_⟩ := dates_valid hj'
  have hki := mem_range.mp (mem_filter.mp (hK hk)).1
  have hu' := (mem_Icc.mp (hv k hk).1).2
  have ht'' := hu'.trans ((block_order r hki).le.trans ((mem_Icc.mp ht).1.trans ht'))
  exact fit.stable n k (v k) j (hv k hk).2 hl hu hu' ht'' _ hd

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

theorem lower_delete (O : Set ℕ) (F : ℕ → ℝ) {m M s b t : ℕ}
    (hm : m ≤ M) (hs : M ≤ s) :
    trimmed O F m s b t = trimmed O F M s b t := by
  simp only [trimmed,keepSegment,hm.trans hs,hs,true_and]

theorem charge (r : Resets) (B : Budget) {Ω : Type*} (Y : ℕ → Ω → ℝ)
    (O : Set ℕ) (z : Ω) (m a : ℕ) (hm : m ≤ r.s a) (p : ℕ → ℕ)
    (u : Eligible r) (ha : a ≤ u.val.2) (K : Finset ℕ) (v : ℕ → ℕ) (t : ℕ)
    (hK : K ⊆ longBlocks r u.val.2)
    (hv : ∀ k ∈ K, v k ∈ (blockWindow r k).times ∧ r.s a ≤ r.s k)
    (h : slab (fun i => (p i:ℝ)) t +
      (∑ k ∈ K, max (slab (fun i => (p i:ℝ)) (v k) - r.g (lastDate r k+1)) 0) +
        resetBuffer r u <
      trimmed O (maskedSum Y O z) (r.s a) (r.s u.val.2) (2^u.val.1) t +
      ∑ k ∈ K, trimmed O (maskedSum Y O z) (r.s a) (r.s k) (lastDate r k) (v k)) (D : ℕ → ℝ) :
    testPenalty (grid r B) u.val.1 (encode B u.val.1 (u.val.2,t,p t)
        (records K v (fun k => p (v k))) D) ≤
      ∑ j ∈ used r O m u.val.1 (u.val.2,t,p t) (records K v (fun k => p (v k))), Y j z := by
  rw [used_sum Y O z m _ _ _ _ _ _ hK (fun k hk => (mem_Icc.mp (hv k hk).1).2)]
  simp only [testPenalty,encode,grid_tax]
  simp only [slab,Int.floor_natCast,Int.cast_natCast] at h
  refine (add_le_add_right (buffer_le r u) _).trans (h.le.trans ?_)
  apply add_le_add
  · exact (lower_delete O _ hm (r.mono.monotone ha)).symm.le
  exact sum_le_sum fun k hk => (lower_delete O _ hm (hv k hk).2).symm.le

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable {A I : Type*} [MeasurableSpace A] [Fintype I]
    {r : Resets} {B : Budget} {b : Rows I A} {R : ℕ → ℝ}
    {z : Physical A} {p : ℕ → ℕ} {D : ℕ → ℝ} {a : ℕ}

theorem ticket_win (fit : Fits r B b R z p D a) (O : Set ℕ) (m : ℕ) (hm : m ≤ r.s a)
    (hH : 2 ≤ B.H) (hJ : 4/r.δ ≤ (B.J:ℝ))
    (u : Eligible r) (ha : a ≤ u.val.2)
    (ht : trimmedTicket r O (maskedSum b.actual O z) (fun j => (p j:ℝ)) (r.s a) u) :
    ∃ c ∈ candidates (grid r B) u.val.1,
      (∀ j ∈ selected r O m u.val.1 c,
        b.row (predict r B O m R u.val.1 c j) = b.row (productPhase z.1.1 z.1.2 j)) ∧
      testPenalty (grid r B) u.val.1 c ≤ ∑ j ∈ selected r O m u.val.1 c, b.actual j z := by
  obtain ⟨K,v,t,hK,hv,ht',h⟩ := ht
  obtain ⟨ht₁,_,ht₂,_⟩ := mem_filter.mp ht'
  rw [pow_succ,mul_comm] at ht₂
  have hs := (mem_Icc.mp ht₁).1
  have hv' : ∀ k ∈ K, v k ∈ (blockWindow r k).times ∧ r.s a ≤ r.s k :=
    fun k hk => ⟨(hv k hk).1,(hv k hk).2.1⟩
  have hc := in_codes r B u.val.1 u.val.2 t K v p hH hJ hs ht₂.le hK
    (fun k hk => (hv k hk).1) (fit.height _)
  refine ⟨_,encode_mem B u.val.1 r _ _ D hc (fit.terminal _ _ ht₂.le) ?_,
    match_rows fit O m _ _ _ K v ha ht₁ ht₂.le hK hv',
    charge r B b.actual O z m a hm p u ha K v t hK hv' h D⟩
  intro w hw
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_toList.mp hw)
  exact fit.earlier _ _ _ _ _ hs ht₂.le (mem_range.mp (mem_filter.mp (hK hk)).1)
    (hv' k hk).2 (hv' k hk).1

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    {r : Resets} {B : Budget} {b : Rows I A} {R : ℕ → ℝ}
    {z : Physical A} {p : ℕ → ℕ} {D : ℕ → ℝ} {a : ℕ}

def fitsPath (r : Resets) (B : Budget) (b : Rows I A) (R : ℕ → ℝ) (z : Physical A) :=
  ∃ (p : ℕ → ℕ) (D : ℕ → ℝ),
    (∃ c : ℝ, 0 ≤ c ∧ ∀ t, (p t:ℝ) ≤ maskedSum multiplier Set.univ z t+c) ∧
      ∀ᶠ a : ℕ in atTop, Fits r B b R z p D a

theorem observer_separation (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)
    (hH : 2 ≤ B.H) (hJ : 4/r.δ ≤ (B.J:ℝ))
    (μ : Measure (Physical A))
    (hp : ∀ᵐ z ∂μ, ∀ j, 0 < b.factor O z.1 j (z.2 j))
    (hw : ∀ᵐ z ∂μ, b.crossings O r z)
    (hf : ∀ᵐ z ∂μ, fitsPath r B b R z) (m : ℕ) :
    (Measure.infinitePi q).map (dropLetters m) ⟂ₘ (μ.map Prod.snd).map (dropLetters m) := by
  refine phase_separation b O hq (grid r B) (selected r O m) (predict r B O m R)
    (fun _ _ _ hj => (used_valid hj).2) μ m (fun _ _ _ hj => (used_valid hj).1) hp ?_
  filter_upwards [hw,hf] with z hz h
  obtain ⟨p,D,hp',he⟩ := h
  obtain ⟨a,ha,fit⟩ := ((eventually_ge_atTop m).and he).exists
  have hcross := hz (fun t => (p t:ℝ)) hp' a
  have hl := (eligible_block_tendsto r).eventually (eventually_ge_atTop a)
  intro hfail
  exact hcross ((hl.and ((eligible_epoch_tendsto r).eventually hfail)).mono
    fun u hu ht => hu.2 (ticket_win fit O m (ha.trans (r.mono.id_le _)) hH hJ u hu.1 ht))

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)

omit [IsProbabilityMeasure m] in
theorem interval_bound {a d : ℝ} (had : a ≤ d) :
    m.real (Set.Icc a d) ≤ (d-a)*l.M := by
  rw [l.weight measurableSet_Icc]
  have h := setIntegral_mono_on l.hi.integrableOn
    (integrableOn_const (C:=l.M) (by simp : volume (Set.Icc a d) ≠ ⊤))
    measurableSet_Icc (fun x _ => (l.hb x).2)
  refine h.trans ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le had,smul_eq_mul]

theorem cut_bound {u ε : ℝ} (hu : 1 ≤ u) (he : 0 ≤ ε) (c : ℝ) :
    m.real {x | |Int.fract (u*x)-c| ≤ ε} ≤ (l.d+1)*(2*l.M)*ε := by
  have hu' := zero_lt_one.trans_le hu
  have hd := l.ha.trans_le l.had
  let S := range (⌊u*l.d⌋₊ + 1)
  let E := fun k : ℕ => Set.Icc (((k:ℝ)+c-ε)/u) (((k:ℝ)+c+ε)/u)
  have hs : {x | |Int.fract (u*x)-c| ≤ ε} ≤ᵐ[m] ⋃ k ∈ S, E k := by
    filter_upwards [l.support] with x hx h
    obtain ⟨ha,hb⟩ := abs_le.mp (show |Int.fract (u*x)-c| ≤ ε from h)
    have hp := mul_pos hu' (l.ha.trans_le hx.1)
    refine Set.mem_iUnion₂.mpr ⟨⌊u*x⌋₊,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (mul_le_mul_of_nonneg_left hx.2 hu'.le))),?_⟩
    rw [Int.fract,← Int.natCast_floor_eq_floor hp.le,Int.cast_natCast] at ha hb
    exact ⟨(div_le_iff₀ hu').mpr (by linarith),(le_div_iff₀ hu').mpr (by linarith)⟩
  have hM := l.height
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans ((measureReal_biUnion_finset_le S E).trans ?_)
  calc
    _ ≤ ∑ _k ∈ S, (2*ε/u)*l.M := by
      refine sum_le_sum ?_
      intro k _
      refine (interval_bound l (div_le_div_of_nonneg_right
        (show (k:ℝ)+c-ε ≤ k+c+ε by linarith) hu'.le)).trans ?_
      exact le_of_eq (by ring)
    _ = (S.card:ℝ)*((2*ε/u)*l.M) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (u*(l.d+1))*((2*ε/u)*l.M) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simp only [S,card_range,Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le (by positivity : 0 ≤ u*l.d)]
    _ = _ := by field_simp

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

def away (c : ℝ) (u : ℕ → ℝ) (x : ℝ) :=
  ∀ᶠ n : ℕ in atTop, 1 ≤ u n → 1/(n:ℝ)^2 < |Int.fract (u n*x)-c|

theorem avoid {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
    (c : ℝ) (u : ℕ → ℝ) : ∀ᵐ x ∂m, away c u x := by
  let E := fun n : ℕ => {x : ℝ | 1 ≤ u n ∧ |Int.fract (u n*x)-c| ≤ 1/(n:ℝ)^2}
  have hM := l.height
  have hd := l.ha.trans_le l.had
  have hs : Summable fun n : ℕ => m.real (E n) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).mul_left
        ((l.d+1)*(2*l.M)))
    intro n
    by_cases hu : 1 ≤ u n
    · exact (measureReal_mono (fun _ hx => hx.2)).trans (cut_bound l hu (by positivity) c)
    · simp only [E,hu,false_and,Set.ofPred_false,measureReal_empty]
      positivity
  have h := hs.tsum_ofReal_ne_top
  simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  filter_upwards [ae_eventually_notMem h] with x hx
  exact hx.mono fun n hn hu => lt_of_not_ge fun h' => hn ⟨hu,h'⟩

theorem away_meas {Ω : Type*} [MeasurableSpace Ω] (c : ℝ)
    (u : Ω → ℕ → ℝ) (x : Ω → ℝ) (hu : ∀ n, Measurable fun z => u z n) (hx : Measurable x) :
    MeasurableSet {z | away c (u z) (x z)} := by
  have hfr : Measurable (Int.fract : ℝ → ℝ) := by
    have hf : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable fun k => by
      rw [Int.preimage_floor_singleton]; exact measurableSet_Ico
    exact measurable_id.sub ((measurable_of_countable (fun k : ℤ => (k:ℝ))).comp hf)
  simp only [away,eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => ?_
  refine MeasurableSet.iInter fun _ => ?_
  simp only [imp_iff_not_or,Set.ofPred_or]
  exact (measurableSet_le measurable_const (hu n)).compl.union
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hfr.comp ((hu n).mul hx)).sub_const c)))

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

def rest (x : Scales) (w : ℝ) (t : ℕ) := exp w * ∏ j ∈ Icc 2 t, x j

theorem split_first (x : Scales) (w : ℝ) (t : ℕ) (ht : 1 ≤ t) :
    rest x w t * x 1 = productPhase x w t := by
  rw [rest,productPhase,← prod_Ioc_mul_eq_prod_Icc ht]
  rw [show Ioc 1 t = Icc 2 t by ext j; simp; omega]
  ring

theorem rest_m (t : ℕ) : Measurable (fun z : Scales × ℝ => rest z.1 z.2 t) := by
  unfold rest
  fun_prop

theorem avoid_physical {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (c : ℝ) :
    ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ => m)).prod μ₀, away c (rest z.1 z.2) (z.1 1) := by
  let M := Measure.infinitePi (fun _ : ℕ => m)
  have hm := away_meas c (fun z : Scales × ℝ => rest z.1 z.2)
    (fun z => z.1 1) rest_m (by fun_prop)
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  have hh := away_meas c (fun z : ℝ × Scales => rest z.2 z.1)
    (fun z => z.2 1) (fun t => (rest_m t).comp measurable_swap) (by fun_prop)
  have ha : ∀ᵐ z ∂μ₀.prod M, away c (rest z.2 z.1) (z.2 1) := by
    apply (Measure.ae_prod_iff_ae_ae hh).mpr
    filter_upwards with w
    have hg := resample_letter (fun _ : ℕ => m) 1
    have hmw := away_meas c (fun x => rest x w) (fun x => x 1)
      (fun t => (rest_m t).comp (measurable_id.prodMk measurable_const)) (measurable_pi_apply _)
    rw [← show (M.prod m).map (fun z => Function.update z.1 1 z.2) = M from hg.map_eq,
      ae_map_iff hg.measurable.aemeasurable hmw]
    apply (Measure.ae_prod_iff_ae_ae (hmw.preimage hg.measurable)).mpr
    filter_upwards with x
    have he (y : ℝ) : rest (Function.update x 1 y) w = rest x w := by
      funext t
      unfold rest
      congr 1
      exact prod_congr rfl fun j hj => Function.update_of_ne
        (show j ≠ 1 by have := (mem_Icc.mp hj).1; omega) _ _
    filter_upwards [avoid l c (rest x w)] with y hy
    simpa only [he,Function.update_self] using hy
  exact (Measure.ae_prod_iff_ae_ae hm).mp (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha)

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

theorem safe_row {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)
    {x y ε : ℝ} (h : |y-x| ≤ ε)
    (hl : ∀ i, ε < |Int.fract x-b.left i|) (hr : ∀ i, ε < |Int.fract x-b.right i|) :
    b.row y = b.row x := by
  let i := b.label (Int.fract x)
  have hx : Int.fract x ∈ Set.Ico (b.left i) (b.right i) :=
    ((b.partition _ ⟨Int.fract_nonneg x,Int.fract_lt_one x⟩).2 i (mem_univ _)).mpr rfl
  have h₁ := hl i
  have h₂ := hr i
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at h₁
  rw [abs_of_neg (sub_neg.mpr hx.2)] at h₂
  obtain ⟨ha,hb⟩ := abs_le.mp h
  let z := y - (⌊x⌋:ℝ)
  have hz : z ∈ Set.Ico (b.left i) (b.right i) := by
    unfold z
    rw [Int.fract] at h₁ h₂
    exact ⟨by linarith,by linarith⟩
  have hz' : z ∈ Set.Ico (0:ℝ) 1 := ⟨(b.endpoints i).1.trans hz.1,
    hz.2.trans_le (b.endpoints i).2.2⟩
  have hy : Int.fract y = z := by
    calc
      _ = Int.fract (z + (⌊x⌋:ℝ)) := by rw [show z + (⌊x⌋:ℝ) = y from sub_add_cancel _ _]
      _ = z := by rw [Int.fract_add_intCast,Int.fract_eq_self.mpr hz']
  have hi := ((b.partition z hz').2 i (mem_univ _)).mp hz
  rw [row,row,hy,← hi]

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable {A I : Type*} [MeasurableSpace A] [Fintype I]
    (b : Rows I A)

def protectedRows (x : Scales) (w : ℝ) :=
  ∀ᶠ j : ℕ in atTop, 1 ≤ rest x w j → ∀ y : ℝ,
    |y-productPhase x w j| ≤ 1/(j:ℝ)^2 → b.row y = b.row (productPhase x w j)

theorem protect {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ => m)).prod μ₀, protectedRows b z.1 z.2 := by
  have hl := ae_all_iff.mpr (fun i => avoid_physical l μ₀ (b.left i))
  have hr := ae_all_iff.mpr (fun i => avoid_physical l μ₀ (b.right i))
  filter_upwards [hl,hr] with z h₁ h₂
  unfold away at h₁ h₂
  filter_upwards [eventually_all.mpr h₁,eventually_all.mpr h₂,eventually_ge_atTop 1] with j hj hj' hp
  intro hu y hy
  apply safe_row b hy
  · intro i
    rw [← split_first _ _ _ hp]
    exact hj i hu
  intro i
  rw [← split_first _ _ _ hp]
  exact hj' i hu

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

theorem tail_cost {ε D r t : ℝ} (he : 0 < ε) (hd : 0 < D) (hr : 0 < r) (ht : 1 ≤ t) :
    exp (-((ε*r+(2*D/ε)*log t)^2)/(D*r)) ≤ 1/t^4 := by
  have ht' := zero_lt_one.trans_le ht
  rw [← exp_log (by positivity : 0 < 1/t^4),exp_le_exp,log_div one_ne_zero
    (by positivity),log_one,log_pow,div_le_iff₀ (by positivity)]
  push_cast
  have h : ε*r*((2*D/ε)*log t) = 2*D*r*log t := by field_simp
  nlinarith only [sq_nonneg (ε*r-(2*D/ε)*log t),h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def regular (S : ℕ → ℝ) (χ ε K : ℝ) :=
  ∀ᶠ t : ℕ in atTop, ∀ j : ℕ, j ≤ t →
    |S t-S j-χ*((t:ℝ)-j)| ≤ ε*((t:ℝ)-j)+K*log t

theorem all_intervals (Y : ℕ → Ω → ℝ) {χ ε a b : ℝ} (he : 0 < ε) (hab : a < b)
    (hi : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc a b)
    (hv : ∀ i, (∫ ω, Y i ω ∂μ) = χ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂μ, regular (maskedSum Y Set.univ ω) χ ε K := by
  obtain ⟨D,hd,h⟩ := bounded_absolute_tail hab hi hm hb hv
  let K := 2*D/ε
  have hk : 0 < K := by unfold K; positivity
  let E := fun t j : ℕ => {ω | ε*((t:ℝ)-j)+K*log t <
    |∑ i ∈ Ioc j t, (Y i ω - χ)|}
  have hs : Summable fun t : ℕ => μ.real (⋃ j ∈ range t, E t j) := by
    apply ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (3:ℕ))).mul_left
      2).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    have ht₀ := zero_lt_one.trans_le ht'
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range t, 2*(1/(t:ℝ)^4) := by
        apply sum_le_sum
        intro j hj
        have hjt := mem_range.mp hj
        have hr : 0 < (t:ℝ)-j := sub_pos.mpr (by exact_mod_cast hjt)
        have hc : ((Ioc j t).card:ℝ) ≤ 2*((t:ℝ)-j) := by
          rw [Nat.card_Ioc,Nat.cast_sub hjt.le]; linarith
        have hl := log_nonneg ht'
        exact (h _ _ hr hc _ (by positivity)).trans
          (mul_le_mul_of_nonneg_left (tail_cost he hd hr ht') (by norm_num))
      _ = 2*(1/(t:ℝ)^3) := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp
  have hs' := hs.tsum_ofReal_ne_top
  simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hs'
  refine ⟨K,hk,?_⟩
  filter_upwards [ae_eventually_notMem hs'] with ω hω
  filter_upwards [hω,eventually_ge_atTop 1] with t ht ht' j hj
  rcases hj.eq_or_lt with rfl|hj'
  · simp only [sub_self,mul_zero,abs_zero,zero_add]
    exact mul_nonneg hk.le (log_nonneg (by exact_mod_cast ht'))
  have h₁ := masked_increment Y Set.univ ω χ hj
  simp only [observationCount_univ,Set.mem_univ,filter_true] at h₁
  have hh : |∑ i ∈ Ioc j t, (Y i ω - χ)| ≤ ε*((t:ℝ)-j)+K*log t :=
    le_of_not_gt (fun hh => ht (Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hj',hh⟩))
  rw [← h₁] at hh
  convert hh using 2
  ring

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

def total (x : Scales) (t : ℕ) := ∑ j ∈ Icc 1 t, log (x j)

theorem regular_ae {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
    {χ ε : ℝ} (he : 0 < ε) (hχ : χ = ∫ x, log x ∂m) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => m),
      goodPath l.H x ∧ regular (total x) χ ε K := by
  let M := Measure.infinitePi (fun _ : ℕ => m)
  let Y := fun i (x : Scales) => log (x i)
  have hi : iIndepFun Y M := iIndepFun_infinitePi (X:=fun _ => log) (fun _ => measurable_log)
  have hm (i : ℕ) : MeasurePreserving (fun x : Scales => x i) M m :=
    measurePreserving_eval_infinitePi (fun _ => m) i
  have ha (i : ℕ) := (hm i).quasiMeasurePreserving.ae l.positive
  have hb (i : ℕ) : ∀ᵐ x ∂M, Y i x ∈ Set.Icc (-l.H-1) l.H := by
    filter_upwards [ha i] with x hx
    exact ⟨(sub_le_self _ zero_le_one).trans (abs_le.mp hx.2).1,(abs_le.mp hx.2).2⟩
  have hv (i : ℕ) : (∫ x, Y i x ∂M) = χ := by
    have h := integral_map (μ:=M) (hm i).measurable.aemeasurable
      measurable_log.aestronglyMeasurable
    rw [(hm i).map_eq] at h
    exact h.symm.trans hχ.symm
  obtain ⟨K,hK,h⟩ := all_intervals Y he (by linarith [l.H_nonneg]) hi
    (fun i => (hm i).measurable.log) hb hv
  refine ⟨K,hK,?_⟩
  filter_upwards [ae_all_iff.mpr ha,h] with x hx hx'
  refine ⟨fun i _ => hx i,?_⟩
  have heq : maskedSum Y Set.univ x = total x := funext fun t => maskedSum_univ _ _ _
  exact heq ▸ hx'

theorem log_small {K ε : ℝ} (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, K*log t ≤ ε*(t:ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).bound
    (div_pos he hk)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h,
    eventually_ge_atTop 1] with t ht ht'
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)] at ht
  have hh := (le_abs_self _).trans ht
  rwa [div_mul_eq_mul_div,le_div_iff₀ hk,mul_comm (log _)] at hh

theorem slopes {x : Scales} {χ ε K : ℝ} (hk : 0 < K) (he : 0 < ε)
    (h : regular (total x) χ ε K) :
    ∀ᶠ t : ℕ in atTop, (χ-2*ε)*t ≤ total x t ∧ total x t ≤ (χ+2*ε)*t := by
  filter_upwards [h,log_small hk he] with t ht hl
  have hh := abs_le.mp (ht 0 (Nat.zero_le t))
  simp only [show total x 0 = 0 by simp [total],Nat.cast_zero,sub_zero] at hh
  constructor <;> linarith

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

theorem phase_bound {w S R x j : ℝ} (hj : 2 ≤ j) (hw : 4*exp w ≤ j^2) (hs : 0 ≤ S)
    (h : |w+S-(R+x)| ≤ 2*exp (-S-4*log j)) :
    |exp (R+x) - exp (w+S)| ≤ 1/j^2 := by
  have hj' : 0 < j := by linarith
  have ht : exp (-S-4*log j) = exp (-S)/j^4 := by
    rw [exp_sub,show 4*log j = log (j^4) by rw [Real.log_pow];norm_num,exp_log (by positivity)]
  have he : 2*exp (-S-4*log j) ≤ 1 := by
    rw [ht,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have ha := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hj 4
    linarith
  rw [abs_sub_comm] at h
  have ha := (abs_exp_sub_one_le (h.trans he)).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  calc
    _ = exp (w+S) * |exp (R+x-(w+S))-1| := by
      conv_rhs => rw [← abs_of_pos (exp_pos (w+S)),← abs_mul,exp_sub,mul_sub,
        mul_div_cancel₀ _ (exp_pos _).ne',mul_one]
    _ ≤ exp (w+S) * (2*(2*exp (-S-4*log j))) :=
      mul_le_mul_of_nonneg_left ha (exp_pos _).le
    _ = 4*exp w/j^4 := by rw [ht,exp_add,exp_neg];field_simp;ring
    _ ≤ 1/j^2 := by field_simp; exact hw

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

def levels (x : Scales) (t : ℕ) := ⌊total x t⌋₊

theorem round_safe {x : Scales} {χ ε K : ℝ} (hh : ε ≤ χ) (hk : 0 < K)
    (h : regular (total x) χ ε K) :
    ∀ᶠ u : ℕ in atTop, ∀ j : ℕ, 1 ≤ j → j ≤ u → ∀ n : ℕ, u ≤ 2*2^n →
      width (2*K+10) (2^n) (levels x u) ≤ exp (-(total x j)-4*log j) := by
  filter_upwards [h,eventually_ge_atTop 8,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with u hu hu' h₀ j hj hju n hn
  have hu₀ : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hj₀ : (0:ℝ) < j := by exact_mod_cast hj
  have hT : (0:ℝ) < 2^n := by positivity
  have ht : (u:ℝ) ≤ 2*2^n := by exact_mod_cast hn
  have hl : log (u:ℝ) ≤ 2*log ((2:ℝ)^n) := by
    have h₁ : 8 ≤ (u:ℝ) := by exact_mod_cast hu'
    have h₂ : (u:ℝ) ≤ ((2:ℝ)^n)^2 := by nlinarith
    simpa only [log_pow,Nat.cast_ofNat,mul_assoc] using log_le_log hu₀ h₂
  change 1 ≤ log (u:ℝ) at h₀
  have h₃ := (abs_le.mp (hu j hju)).1
  have h₄ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr
    (Nat.cast_le.mpr hju : (j:ℝ) ≤ u))
  have h₅ := log_le_log hj₀ (Nat.cast_le.mpr hju)
  have h₆ := Nat.lt_floor_add_one (total x u)
  rw [width,rpow_def_of_pos hT,← exp_add,exp_le_exp]
  unfold levels
  linarith only [h₀,h₃,h₄,h₅,h₆,hl,mul_le_mul_of_nonneg_left hl hk.le]

theorem fine_safe {x : Scales} {χ Γ ε K C : ℝ} (hk : 0 < K) (he : 0 < ε)
    (hc : 0 < C) (hg : χ+3*ε ≤ Γ) (h : regular (total x) χ ε K) :
    ∀ᶠ j : ℕ in atTop, C*exp (-Γ*j) ≤ exp (-(total x j)-4*log j) := by
  filter_upwards [slopes hk he h,log_small (by norm_num : (0:ℝ) < 5) he,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (log C))] with j hj hl hc'
  change log C ≤ log (j:ℝ) at hc'
  conv_lhs => lhs; rw [← exp_log hc]
  rw [← exp_add,exp_le_exp]
  linarith only [hc',hj.2,hl,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg j : (0:ℝ) ≤ j)]

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

def residual (x y : Scales) (w : ℝ) (t : ℕ) := w + total x t - total y t

def close (r : Resets) (Γ L : ℝ) (x y : Scales) : Prop :=
  (∀ k j : ℕ, r.s k < j → j ≤ lastDate r k →
    |log (x j)-log (y j)| ≤ L*exp (-Γ*j)) ∧
  (∀ k j : ℕ, lastDate r k < j →
    |log (x j)-log (y j)| ≤ L*exp (-(r.g (lastDate r k+1))))

variable {x y : Scales} {r : Resets} {Γ L : ℝ}

theorem residual_step (w : ℝ) (j : ℕ) :
    residual x y w (j+1) = residual x y w j + (log (x (j+1))-log (y (j+1))) := by
  unfold residual total
  rw [sum_Icc_succ_top (Nat.succ_pos j),sum_Icc_succ_top (Nat.succ_pos j)]
  ring

theorem fine_cost (h : close r Γ L x y) (hg : 0 < Γ) (hl : 0 < L)
    (w : ℝ) {k j u : ℕ} (hj : r.s k ≤ j) (hju : j ≤ u) (hu : u ≤ lastDate r k) :
    |residual x y w u - residual x y w j| ≤ L/(exp Γ-1)*exp (-Γ*j) := by
  let F := fun t : ℕ => L/(exp Γ-1)*exp (-Γ*t)
  have hp : 0 < exp Γ - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hg)
  suffices |residual x y w u - residual x y w j| ≤ F j - F u from
    this.trans (sub_le_self _ (by unfold F; positivity))
  induction u, hju using Nat.le_induction with
  | base => simp
  | succ u hju ih =>
    have h' := h.1 k (u+1) (by omega) hu
    have hh : F (u+1) + L*exp (-Γ*(u+1:ℕ)) = F u := by
      unfold F
      rw [show exp (-Γ*(u:ℝ)) = exp Γ * exp (-Γ*(u+1:ℕ)) by
        rw [← exp_add]; push_cast; congr 1;ring]
      field_simp
      ring
    rw [residual_step,add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add (ih (by omega)) h').trans (by linarith))

theorem coarse_cost (h : close r Γ L x y) (hl : 0 < L)
    (w : ℝ) {k t : ℕ} (ht : lastDate r k ≤ t) :
    |residual x y w t - residual x y w (lastDate r k)| ≤
      (t:ℝ)*(L*exp (-(r.g (lastDate r k+1)))) := by
  induction t, ht using Nat.le_induction with
  | base => rw [sub_self,abs_zero]; positivity
  | succ t ht ih =>
    rw [residual_step,add_sub_right_comm,Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (h.2 k _ (by omega)))

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable {A I : Type*} [MeasurableSpace A] [Fintype I]
    {b : Rows I A} {x y : Scales} {w H χ ε K Γ L : ℝ} {r : Resets}

theorem stabilized (hg : goodPath H x) (h : regular (total x) χ ε K)
    (hk : 0 < K) (he : 0 < ε) (hh : 2*ε < χ) (hf : χ+3*ε ≤ Γ)
    (hc : close r Γ L x y) (hl : 0 < L) (hp : protectedRows b x w) :
    ∀ᶠ a : ℕ in atTop, ∀ n k u j : ℕ, r.s a ≤ r.s k → r.s k ≤ j →
      j ≤ u → u ≤ lastDate r k → u ≤ 2*2^n → ∀ d : ℝ,
      |residual x y w u - d| ≤ width (2*K+10) (2^n) (levels x u) →
      b.row (exp (total y j+d)) = b.row (productPhase x w j) := by
  have hΓ : 0 < Γ := by linarith
  have hC : 0 < L/(exp Γ-1) := div_pos hl (sub_pos.mpr (one_lt_exp_iff.mpr hΓ))
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((H-w)/(χ-2*ε)))
  have hs := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (4*exp w))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((round_safe (by linarith : ε ≤ χ) hk h).and
    ((fine_safe hk he hC hf h).and ((slopes hk he h).and (hp.and
      (ht.and (hs.and (eventually_ge_atTop 2)))))))
  filter_upwards [eventually_ge_atTop N] with a ha n k u j hak hj hju hu ht' d hd
  have hj' := ha.trans ((r.mono.id_le a).trans (hak.trans hj))
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hN j hj'
  have rj : 1 ≤ j := by omega
  have hj₀ : 2 ≤ (j:ℝ) := by exact_mod_cast h₆
  have hinc := (div_le_iff₀ (by linarith : 0 < χ-2*ε)).mp h₄
  have ht₀ : 0 ≤ total x j := (mul_nonneg (by linarith : 0 ≤ χ-2*ε)
    (Nat.cast_nonneg j)).trans h₂.1
  have hrest : 1 ≤ rest x w j := by
    rw [← mul_le_mul_iff_left₀ (hg 1 le_rfl).1,one_mul,split_first x w j rj,
      prod_phase_exp hg]
    conv_lhs => rw [← exp_log (hg 1 le_rfl).1]
    apply exp_le_exp.mpr
    change log (x 1) ≤ w + total x j
    linarith only [hinc,h₂.1,(abs_le.mp (hg 1 le_rfl).2).2]
  apply h₃ hrest
  rw [prod_phase_exp hg]
  change 4*exp w ≤ (j:ℝ) at h₅
  refine phase_bound hj₀ (h₅.trans (by nlinarith)) ht₀ ?_
  change |w+total x j-(total y j+d)| ≤ 2*exp (-(total x j)-4*log j)
  rw [show w + total x j - (total y j + d) =
    (residual x y w j - residual x y w u) + (residual x y w u - d) by unfold residual; ring,
    two_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_sub_comm]
    exact (fine_cost hc hΓ hl w hj hju hu).trans h₁
  exact hd.trans ((hN u (hj'.trans hju)).1 j rj hju n ht')

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable {x y : Scales} {w χ ε K Γ γ L : ℝ} {r : Resets}

def price (Γ L : ℝ) := L/(exp Γ-1)+2*L+1

theorem offset_bound (h : regular (total x) χ ε K)
    (hk : 0 < K) (he : 0 < ε) (hh : γ+3*ε ≤ χ) (hf : χ+3*ε ≤ Γ)
    (hc : close r Γ L x y) (hl : 0 < L) (hg : 0 ≤ γ) (hr : ∀ j : ℕ, r.g j ≤ γ*j)
    (B : Budget) (hb : price Γ L ≤ B.C) (w : ℝ) :
    ∀ᶠ a : ℕ in atTop, ∀ n i t k u : ℕ, r.s i ≤ t → t ≤ 2*2^n → k < i →
      r.s a ≤ r.s k → u ∈ (blockWindow r k).times →
      |residual x y w u - center B n (i,t,levels x t) (residual x y w)| ≤
        B.C*2^n*exp (-precision r (k,u,levels x u)) := by
  have hΓ : 0 < Γ := by linarith
  have hC := div_pos hl (sub_pos.mpr (one_lt_exp_iff.mpr hΓ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((slopes hk he h).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1/ε))))
  filter_upwards [eventually_ge_atTop N] with a ha n i t k u ht ht' hki hak hu
  let p := precision r (k,u,levels x u)
  let E := exp (-p)
  let D := residual x y w
  have he' : 0 < E := exp_pos _
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
  have hnt := (block_order r hki).trans_le ht
  have hnu := ha.trans ((r.mono.id_le a).trans (hak.trans hu₁))
  obtain ⟨⟨h₁,_⟩,h₂⟩ := hN t (hnu.trans (hu₂.trans hnt.le))
  have h₃ := (hN u hnu).1
  have h₄ : r.g (lastDate r k+1) ≤ γ*t :=
    (hr _).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnt) hg)
  have h₅ : p ≤ r.g (lastDate r k+1) := min_le_right _ _
  have h₆ : p ≤ (levels x t:ℝ) := by
    have h' := (div_le_iff₀ he).mp h₂
    unfold levels
    linarith only [h',h₁,h₄,h₅,Nat.lt_floor_add_one (total x t),
      mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  have h₇ : p ≤ Γ*u := by
    refine (min_le_left (levels x u:ℝ) _).trans ((Nat.floor_le ?_).trans (h₃.2.trans ?_))
    · exact (mul_nonneg (by linarith : 0 ≤ χ-2*ε) (Nat.cast_nonneg u)).trans h₃.1
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg u)
  have hT : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hT' : (t:ℝ) ≤ 2*2^n := by exact_mod_cast ht'
  have hF : |D (lastDate r k)-D u| ≤ L/(exp Γ-1)*2^n*E := by
    apply (fine_cost hc hΓ hl w hu₁ hu₂ le_rfl).trans
    exact mul_le_mul (le_mul_of_one_le_right hC.le hT) (exp_le_exp.mpr (by linarith))
      (exp_pos _).le (by positivity)
  have hG : |D t-D (lastDate r k)| ≤ 2*L*2^n*E := by
    apply (coarse_cost hc hl w hnt.le).trans
    rw [← mul_assoc]
    exact mul_le_mul (by nlinarith) (exp_le_exp.mpr (neg_le_neg h₅))
      (exp_pos _).le (by positivity)
  have hR : |D t-center B n (i,t,levels x t) D| ≤ 2^n*E := by
    obtain ⟨h₀,h'⟩ := digit_error (zero_lt_one.trans_le hT) B.P (levels x t) (D t)
    refine (abs_of_nonneg h₀).le.trans (h'.le.trans ?_)
    apply mul_le_mul _ (exp_le_exp.mpr (neg_le_neg h₆)) (exp_pos _).le (by positivity)
    exact (rpow_le_one_of_one_le_of_nonpos hT (neg_nonpos.mpr B.hp)).trans hT
  have hA := abs_sub_le (D u) (D (lastDate r k)) (D t)
  rw [abs_sub_comm (D u) (D (lastDate r k)),abs_sub_comm (D (lastDate r k)) (D t)] at hA
  refine (abs_sub_le (D u) (D t) _).trans ((add_le_add (hA.trans (add_le_add hF hG)) hR).trans ?_)
  have hf' := mul_le_mul_of_nonneg_right hb (show 0 ≤ (2:ℝ)^n*E by positivity)
  unfold price at hf'
  change _ ≤ B.C*2^n*E
  linarith only [hf']

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable {x y : Scales} {H W χ ε K : ℝ}

theorem total_bound (hx : goodPath H x) (t : ℕ) : |total x t| ≤ H*t := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Icc 1 t, H := sum_le_sum fun j hj => (hx j (mem_Icc.mp hj).1).2
    _ = _ := by simp [Nat.card_Icc,mul_comm]

theorem slab_height (hx : goodPath H x) (hh : 0 ≤ H) {M : ℕ} (hm : 2*H ≤ (M:ℝ))
    (n t : ℕ) (ht : t ≤ 2*2^n) : levels x t ≤ M*2^n := by
  have h₁ : (levels x t:ℝ) ≤ H*t := by
    unfold levels
    by_cases h : 0 ≤ total x t
    · exact (Nat.floor_le h).trans (abs_le.mp (total_bound hx t)).2
    rw [Nat.floor_of_nonpos (not_le.mp h).le,Nat.cast_zero]
    positivity
  have h₂ : (t:ℝ) ≤ 2*2^n := by exact_mod_cast ht
  exact_mod_cast (show (levels x t:ℝ) ≤ M*2^n by
    linarith only [h₁,mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ 2^n),
      mul_le_mul_of_nonneg_left h₂ hh])

theorem residual_bound (hx : goodPath H x) (hy : goodPath H y) (hh : 0 ≤ H)
    {w : ℝ} (hw : |w| ≤ W) {C : ℝ} (hc : W+4*H ≤ C)
    (n t : ℕ) (ht : t ≤ 2*2^n) : |residual x y w t| ≤ C*2^n := by
  have h₂ : (t:ℝ) ≤ 2*2^n := by exact_mod_cast ht
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hw' : W ≤ W*2^n := le_mul_of_one_le_right ((abs_nonneg _).trans hw)
    (one_le_pow₀ (by norm_num))
  linarith only [total_bound hx t,total_bound hy t,hw,hw',mul_le_mul_of_nonneg_left h₂ hh,
    mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 2^n)]

theorem slab_cap (hx : goodPath H x) (hh : 0 ≤ H) (hk : 0 < K) (he : 0 < ε)
    (hc : 2*ε ≤ χ) (h : regular (total x) χ ε K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t, (levels x t:ℝ) ≤ total x t+c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (slopes hk he h)
  refine ⟨H*N,by positivity,?_⟩
  intro t
  unfold levels
  by_cases ht : 0 ≤ total x t
  · exact (Nat.floor_le ht).trans (le_add_of_nonneg_right (by positivity))
  rw [Nat.floor_of_nonpos (not_le.mp ht).le,Nat.cast_zero]
  have hn : t < N := by
    by_contra! h'
    exact ht ((mul_nonneg (sub_nonneg.mpr hc) (Nat.cast_nonneg _)).trans (hN t h').1)
  linarith [(abs_le.mp (total_bound hx t)).1,mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hn.le : (t:ℝ) ≤ N) hh]

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

/-- Diameter of each report fiber, expressed on the support of the multipliers. -/
def Reports {D : Type*} (r : Resets) (f : Scales → D) (a d Γ C : ℝ) :=
  ∀ x y : Scales, (∀ j, x j ∈ Set.Icc a d) → (∀ j, y j ∈ Set.Icc a d) → f x = f y →
    (∀ k, |x (r.s k)-y (r.s k)| ≤ C*exp (-r.g (r.s k))) ∧
    (∀ j : ℕ, 1 ≤ j → j ∉ Set.range r.s → |x j-y j| ≤ C*exp (-Γ*j))

theorem log_diameter {x y a C t : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y)
    (h : |x-y| ≤ C*exp t) : |log x-log y| ≤ C/a*exp t := by
  have one (u v : ℝ) (hu : a ≤ u) (hv : a ≤ v) (hh : |u-v| ≤ C*exp t) :
      log u - log v ≤ C/a*exp t := by
    have h₁ := ha.trans_le hu
    have h₂ := ha.trans_le hv
    rw [← log_div h₁.ne' h₂.ne',div_mul_eq_mul_div]
    refine (log_le_sub_one_of_pos (div_pos h₁ h₂)).trans ?_
    rw [div_sub_one h₂.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) h₂.le).trans
      ((div_le_div_of_nonneg_left (abs_nonneg _) ha hv).trans
        (div_le_div_of_nonneg_right hh ha.le))
  exact abs_sub_le_iff.mpr ⟨one x y hx hy h,one y x hy hx (by rwa [abs_sub_comm])⟩

theorem report_close {D : Type*} {r : Resets} {f : Scales → D} {a d Γ C γ : ℝ}
    (ha : 0 < a) (hc : 0 < C) (hg : 0 ≤ γ) (hf : γ ≤ Γ)
    (hr : ∀ j : ℕ, r.g j ≤ γ*j) (hm : Monotone (r.g ∘ r.s))
    (hs : Reports r f a d Γ C) {x y : Scales} (hx : ∀ j, x j ∈ Set.Icc a d)
    (hy : ∀ j, y j ∈ Set.Icc a d) (he : f x = f y) : close r Γ (C/a) x y := by
  obtain ⟨h₁,h₂⟩ := hs x y hx hy he
  constructor
  · intro k j hj hj'
    refine log_diameter ha (hx j).1 (hy j).1 (h₂ j ((block_bounds r k).1.trans hj) ?_)
    rintro ⟨i,rfl⟩
    have hi := r.mono.lt_iff_lt.mp hj
    exact (block_order r hi).not_ge hj'
  intro k j hj
  have hk : lastDate r k+1 = r.s (k+1) := Nat.sub_add_cancel (block_bounds r (k+1)).1
  refine log_diameter ha (hx j).1 (hy j).1 ?_
  by_cases h : j ∈ Set.range r.s
  · obtain ⟨i,rfl⟩ := h
    have hi : r.s (k+1) ≤ r.s i := hk ▸ (show lastDate r k+1 ≤ r.s i from hj)
    rw [hk]
    exact (h₁ i).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (hm (r.mono.le_iff_le.mp hi)))) hc.le)
  refine (h₂ j (by omega) h).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hc.le)
  rw [neg_mul,neg_le_neg_iff]
  exact (hr _).trans (mul_le_mul hf (Nat.cast_le.mpr (show lastDate r k+1 ≤ j from hj)) (Nat.cast_nonneg _) (hg.trans hf))

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable {A I : Type*} [MeasurableSpace A] [Fintype I]
    {b : Rows I A} {H W χ ε K Γ γ L : ℝ} {r : Resets}

theorem physical_fit {z : Physical A} {y : Scales}
    (hh : 0 ≤ H) (hx : goodPath H z.1.1) (hy : goodPath H y)
    (hw : |z.1.2| ≤ W) (h : regular (total z.1.1) χ ε K)
    (hk : 0 < K) (he : 0 < ε) (hg : 0 ≤ γ) (hg' : γ+3*ε ≤ χ) (hf : χ+3*ε ≤ Γ)
    (hc : close r Γ L z.1.1 y) (hl : 0 < L) (hp : protectedRows b z.1.1 z.1.2)
    (hr : ∀ j : ℕ, r.g j ≤ γ*j)
    (B : Budget) (hP : B.P = 2*K+10) (hH : 2*H ≤ (B.H:ℝ))
    (hC : W+4*H ≤ B.C) (hC' : price Γ L ≤ B.C) :
    fitsPath r B b (total y) z := by
  refine ⟨levels z.1.1,residual z.1.1 y z.1.2,?_,?_⟩
  · obtain ⟨d,hd,hs⟩ := slab_cap hx hh hk he (by linarith) h
    refine ⟨d,hd,fun t => ?_⟩
    rw [maskedSum_univ]
    exact hs t
  filter_upwards [stabilized hx h hk he (by linarith) hf hc hl hp,
    offset_bound h hk he hg' hf hc hl hg hr B hC' z.1.2] with a hs ho
  refine ⟨slab_height hx hh hH,residual_bound hx hy hh hw hC,ho,?_⟩
  rw [hP]
  exact hs

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    {m : Measure ℝ} [IsProbabilityMeasure m] (b : Rows I A) (O : Set ℕ)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (l : BandLaw m)

def typical (W χ ε K : ℝ) (z : Physical A) :=
  (∀ j, z.1.1 j ∈ Set.Icc l.a l.d) ∧ goodPath l.H z.1.1 ∧ |z.1.2| ≤ W ∧
    regular (total z.1.1) χ ε K ∧ protectedRows b z.1.1 z.1.2 ∧
    ∀ j, 0 < b.factor O z.1 j (z.2 j)

theorem typical_ae (hq : ∀ j ∈ O, q j = b.ref)
    {χ W ε : ℝ} (hw : ∀ᵐ w ∂μ₀, |w| ≤ W) (he : 0 < ε)
    (hχ : χ = ∫ t, log t ∂m) : ∃ K : ℝ, 0 < K ∧
      ∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq, typical b O l W χ ε K z := by
  obtain ⟨K,hK,ha⟩ := regular_ae l he hχ
  let M := Measure.infinitePi (fun _ : ℕ => m)
  let Q := b.experiment O q (fun _ => m) μ₀ hq
  have hx : MeasurePreserving Prod.fst Q (M.prod μ₀) :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have hy := b.scales O q hq (fun _ => m) μ₀
  have hc : ∀ᵐ x ∂M, ∀ j, x j ∈ Set.Icc l.a l.d := ae_all_iff.mpr fun j =>
    (measurePreserving_eval_infinitePi (fun _ => m) j).quasiMeasurePreserving.ae l.support
  refine ⟨K,hK,?_⟩
  filter_upwards [hy.quasiMeasurePreserving.ae ha,hy.quasiMeasurePreserving.ae hc,
    (measurePreserving_snd.comp hx).quasiMeasurePreserving.ae hw,
    hx.quasiMeasurePreserving.ae (protect b l μ₀),b.positive_output O q hq (fun _ => m) μ₀]
    with z hz hz' hw' hp hq'
  exact ⟨hz',hz.1,hw',hz.2,hp,hq'⟩

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Observer
open scoped Classical
open SequenceLaw FilterChain RowModel Rows

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    {m : Measure ℝ} [IsProbabilityMeasure m] (b : Rows I A) (O : Set ℕ)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (l : BandLaw m)

omit [IsProbabilityMeasure m] in
theorem singular_fiber (hq : ∀ j ∈ O, q j = b.ref) (r : Resets)
    {W χ γ ε Γ C K : ℝ} (hk : 0 < K) (he : 0 < ε) (hg : 0 ≤ γ)
    (hg' : γ+3*ε ≤ χ) (hf : χ+3*ε ≤ Γ) (hc : 0 < C)
    (hr : ∀ j : ℕ, r.g j ≤ γ*j) (hm : Monotone (r.g ∘ r.s))
    {D : Type*} {f : Scales → D} (hs : Reports r f l.a l.d Γ C)
    (μ : Measure (Physical A)) [IsProbabilityMeasure μ] (d : D)
    (hw : ∀ᵐ z ∂μ, f z.1.1 = d ∧ b.crossings O r z)
    (ht : ∀ᵐ z ∂μ, typical b O l W χ ε K z) (n : ℕ) :
    (Measure.infinitePi q).map (dropLetters n) ⟂ₘ (μ.map Prod.snd).map (dropLetters n) := by
  obtain ⟨y,⟨hy,_⟩,hty⟩ := (hw.and ht).exists
  let L := C/l.a
  have hL : 0 < L := div_pos hc l.ha
  let B : Budget := {
    P := 2*K+10
    C := max 0 (max (W+4*l.H) (price Γ L))
    H := ⌈max 2 (2*l.H)⌉₊
    J := ⌈4/r.δ⌉₊
    hp := by positivity
    hc := le_max_left _ _ }
  have hH : max 2 (2*l.H) ≤ (B.H:ℝ) := Nat.le_ceil _
  have h₂ : 2 ≤ (B.H:ℝ) := (le_max_left _ _).trans hH
  refine observer_separation (B:=B) (R:=total y.1.1) O hq (by exact_mod_cast h₂)
    (Nat.le_ceil _) μ (ht.mono fun _ h => h.2.2.2.2.2) (hw.mono fun _ h => h.2) ?_ n
  filter_upwards [hw,ht] with z hz htz
  have hcl := report_close l.ha hc hg (by linarith : γ ≤ Γ) hr hm hs
    htz.1 hty.1 (hz.1.trans hy.symm)
  exact physical_fit l.H_nonneg htz.2.1 hty.2.1 htz.2.2.1 htz.2.2.2.1 hk he hg hg' hf
    hcl hL htz.2.2.2.2.1 hr B rfl ((le_max_right _ _).trans hH)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))

end Irregular.Observer
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Rows
open scoped Classical
open SequenceLaw FilterChain RowModel
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

open Endpoint Observer
set_option maxHeartbeats 2000000 in
include l in
theorem physical_divergence (r : Resets) (hq : ∀ j ∈ O, q j = b.ref)
    {B : ℝ} (hw : ∀ᵐ w ∂μ₀, |w| ≤ B)
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (hinfo : (∫ t, t ∂infoLaw b (weights b)) = m₀)
    (hvar : (∫ x, (log x - χ)^2 ∂m) = σ^2)
    (hdisp : (∫ y, (y-m₀)^2 ∂infoLaw b (weights b)) = v)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hupper : ∀ y, log (1/b.ref.real {y}) ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hχ : γ < χ) (hg' : ∀ j : ℕ, r.g j ≤ γ*j)
    (hdv : ¬ Summable (maskedMass r O m₀ v χ σ))
    {D : Type*} [MeasurableSpace D] [StandardBorelSpace D]
    {ν : Measure D} [IsProbabilityMeasure ν] {f : Scales → D}
    {Γ C : ℝ} (hΓ : χ < Γ) (hC : 0 < C) (hm : Monotone (r.g ∘ r.s))
    (hs : Reports r f l.a l.d Γ C)
    (hf : MeasurePreserving f (Measure.infinitePi fun _ : ℕ => m) ν) :
    ∃ Q : Kernel D (Letters A), IsMarkovKernel Q ∧
      ν ⊗ₘ Q = (b.experiment O q (fun _ => m) μ₀ hq).map (projected f) ∧
      ∀ᵐ w ∂ν, ∀ n : ℕ, (Measure.infinitePi q).map (dropLetters n) ⟂ₘ
        (Q w).map (dropLetters n) := by
  have hw' : ∀ᵐ w ∂μ₀, -B ≤ w := hw.mono fun _ h => (abs_le.mp h).1
  obtain ⟨K,hK,ha,hb,he⟩ := b.conditional_crossings O μ₀ l r hq hw' m₀ v χ hσ
    hmean hinfo hvar hdisp hγ hM hupper hd hχ hg' hdv hf
  let ε := min (χ-γ) (Γ-χ)/3
  have hε : 0 < ε := by unfold ε; exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hg₁ : γ+3*ε ≤ χ := by unfold ε; linarith [min_le_left (χ-γ) (Γ-χ)]
  have hg₂ : χ+3*ε ≤ Γ := by unfold ε; linarith [min_le_right (χ-γ) (Γ-χ)]
  obtain ⟨J,hJ,ht⟩ := typical_ae b O μ₀ l hq hw hε hmean
  refine ⟨K.map Prod.snd, Kernel.IsMarkovKernel.map K measurable_snd,ha,?_⟩
  filter_upwards [hb,he _ ht] with w hw₁ hw₂ n
  rw [Kernel.map_apply _ measurable_snd]
  exact singular_fiber b O l hq r hJ hε hγ hg₁ hg₂ hC hg' hm hs (K w) w hw₁ hw₂ n

end Irregular.Rows
end
end

#print axioms Irregular.FinitePair.positive
#print axioms Irregular.FinitePair.gap_pos
#print axioms Irregular.FinitePair.same_gap
#print axioms Irregular.FinitePair.gap_distance
#print axioms Irregular.FinitePair.weight_nonneg
#print axioms Irregular.FinitePair.diagonal
#print axioms Irregular.FinitePair.transpose
#print axioms Irregular.FinitePair.row_sum
#print axioms Irregular.FinitePair.col_sum
#print axioms Irregular.FinitePair.mismatch
#print axioms Irregular.FinitePair.weight_measurable
#print axioms Irregular.FinitePair.event
#print axioms Irregular.FinitePair.event_real
#print axioms Irregular.FinitePair.off_diagonal
#print axioms Irregular.FinitePair.prob
#print axioms Irregular.FinitePair.left
#print axioms Irregular.FinitePair.right
#print axioms Irregular.FinitePair.markov
#print axioms Irregular.FinitePair.mass_sum
#print axioms Irregular.FinitePair.mass_measurable
#print axioms Irregular.FinitePair.fst
#print axioms Irregular.FinitePair.snd
#print axioms Irregular.FinitePair.mismatch_prob
#print axioms Irregular.FinitePair.project
#print axioms Irregular.FinitePair.lift_left
#print axioms Irregular.FinitePair.lift_right
#print axioms Irregular.FinitePair.lift_error
#print axioms Irregular.FinitePair.graph_measurable
#print axioms Irregular.FinitePair.graph_fst
#print axioms Irregular.FinitePair.graph_snd
#print axioms Irregular.FinitePair.graph_ae
#print axioms Irregular.FinitePair.match_observations
#print axioms Irregular.FinitePair.step
#print axioms Irregular.BandLaw.input_square
#print axioms Irregular.BandLaw.bin_error
#print axioms Irregular.BandLaw.first_moment
#print axioms Irregular.BandLaw.total_error
#print axioms Irregular.BandLaw.label_discrepancy
#print axioms Irregular.BandLaw.input_mass
#print axioms Irregular.BandLaw.discrepancy_eq
#print axioms Irregular.BandLaw.uniform_label
#print axioms Irregular.BandLaw.joint_error
#print axioms Irregular.BandLaw.phase_coupling
#print axioms Irregular.FinitePair.wrong_measurable
#print axioms Irregular.FinitePair.failure_measurable
#print axioms Irregular.FinitePair.failure_integrable
#print axioms Irregular.FinitePair.averaged
#print axioms Irregular.independent_absolute_tail
#print axioms Irregular.bounded_absolute_tail
#print axioms Irregular.FinitePair.growth_series
#print axioms Irregular.BandLaw.summable_steps
#print axioms Irregular.BandLaw.steps_of_drift
#print axioms Irregular.SequenceLaw.pre_measurable
#print axioms Irregular.SequenceLaw.split
#print axioms Irregular.SequenceLaw.initial
#print axioms Irregular.SequenceLaw.past
#print axioms Irregular.SequenceLaw.step_error
#print axioms Irregular.SequenceLaw.iid_proj
#print axioms Irregular.SequenceLaw.physical_m
#print axioms Irregular.SequenceLaw.position_m
#print axioms Irregular.SequenceLaw.incoming_m
#print axioms Irregular.SequenceLaw.incoming_path
#print axioms Irregular.SequenceLaw.streams
#print axioms Irregular.SequenceLaw.position_indep
#print axioms Irregular.SequenceLaw.position_joint
#print axioms Irregular.SequenceLaw.next_position
#print axioms Irregular.SequenceLaw.realize_error
#print axioms Irregular.SequenceLaw.error_identity
#print axioms Irregular.SequenceLaw.transient
#print axioms Irregular.BandLaw.code_m
#print axioms Irregular.BandLaw.count_bound
#print axioms Irregular.BandLaw.precise
#print axioms Irregular.BandLaw.path_coupling
#print axioms Irregular.SequenceLaw.phase_path
#print axioms Irregular.SequenceLaw.bad_sum
#print axioms Irregular.BandLaw.copy_stream
#print axioms Irregular.SequenceLaw.zip_law
#print axioms Irregular.SequenceLaw.split_law
#print axioms Irregular.SequenceLaw.on_coords
#print axioms Irregular.SequenceLaw.joint_law
#print axioms Irregular.SequenceLaw.switch_law
#print axioms Irregular.SequenceLaw.latent_eq
#print axioms Irregular.SequenceLaw.latent_phase
#print axioms Irregular.SequenceLaw.latent_law
#print axioms Irregular.SequenceLaw.periodic_m
#print axioms Irregular.SequenceLaw.length_law
#print axioms Irregular.SequenceLaw.select_law
#print axioms Irregular.SequenceLaw.emit_m
#print axioms Irregular.SequenceLaw.emit_law
#print axioms Irregular.SequenceLaw.observed_law
#print axioms Irregular.SequenceLaw.pair_law
#print axioms Irregular.SequenceLaw.streams_law
#print axioms Irregular.SequenceLaw.exception_sum
#print axioms Irregular.SequenceLaw.agree
#print axioms Irregular.SequenceLaw.agree_U
#print axioms Irregular.SequenceLaw.agree_L
#print axioms Irregular.SequenceLaw.exception_m
#print axioms Irregular.SequenceLaw.output_coupling
#print axioms Irregular.SequenceLaw.lift_joint
#print axioms Irregular.SequenceLaw.pull_iid
#print axioms Irregular.SequenceLaw.pull_mean
#print axioms Irregular.RowModel.score_reduction
#print axioms Irregular.Endpoint.geometry
#print axioms Irregular.Endpoint.apart
#print axioms Irregular.Endpoint.sizes
#print axioms Irregular.Endpoint.unique
#print axioms Irregular.Endpoint.inside
#print axioms Irregular.Endpoint.address_inj
#print axioms Irregular.Endpoint.spare
#print axioms Irregular.Endpoint.clock_succ
#print axioms Irregular.Endpoint.letter_inj
#print axioms Irregular.Endpoint.clock_sum
#print axioms Irregular.Endpoint.piece_sum
#print axioms Irregular.Endpoint.iid_pick
#print axioms Irregular.Endpoint.identity
#print axioms Irregular.Endpoint.cost_m
#print axioms Irregular.Endpoint.parity_inj
#print axioms Irregular.Endpoint.merge_even
#print axioms Irregular.Endpoint.merge_odd
#print axioms Irregular.Endpoint.merge_law
#print axioms Irregular.Endpoint.make_table
#print axioms Irregular.Endpoint.err_m
#print axioms Irregular.Endpoint.err_eq
#print axioms Irregular.Endpoint.endpoint_of_table
#print axioms Irregular.Endpoint.assemble
#print axioms Irregular.Endpoint.lift_pair
#print axioms Irregular.Endpoint.from_estimate
#print axioms Irregular.RowModel.sum_reduction
#print axioms Irregular.Transport.inv_le
#print axioms Irregular.Transport.inv_m
#print axioms Irregular.Transport.inv_law
#print axioms Irregular.Transport.slope_m
#print axioms Irregular.Transport.slope_le
#print axioms Irregular.Transport.slope_int
#print axioms Irregular.Transport.test_sub
#print axioms Irregular.Transport.test_lip
#print axioms Irregular.Transport.test_exact
#print axioms Irregular.Transport.test_int
#print axioms Irregular.Transport.transport
#print axioms Irregular.Transport.int_total
#print axioms Irregular.Transport.int_normal
#print axioms Irregular.Transport.dual_to_estimate
#print axioms Irregular.Heat.translate
#print axioms Irregular.Heat.exp_int
#print axioms Irregular.Heat.tilt_deriv
#print axioms Irregular.Heat.linear_bound
#print axioms Irregular.Heat.tilt_bound
#print axioms Irregular.Heat.heat_int
#print axioms Irregular.Heat.moving
#print axioms Irregular.Heat.heat_deriv
#print axioms Irregular.Heat.abs_int
#print axioms Irregular.Heat.flux_lip
#print axioms Irregular.Heat.heat_lip
#print axioms Irregular.Heat.twice
#print axioms Irregular.Heat.second
#print axioms Irregular.Heat.small
#print axioms Irregular.Heat.cubic
#print axioms Irregular.Heat.heat_cubic
#print axioms Irregular.Heat.polynomial
#print axioms Irregular.Heat.replacement
#print axioms Irregular.Heat.matched
#print axioms Irregular.Heat.composition
#print axioms Irregular.Heat.split_avg
#print axioms Irregular.Heat.outer_int
#print axioms Irregular.Heat.sum_m
#print axioms Irregular.Heat.sum_int
#print axioms Irregular.Heat.avg_step
#print axioms Irregular.Heat.radius_sq
#print axioms Irregular.Heat.avg_normal
#print axioms Irregular.Heat.normal_centered
#print axioms Irregular.Heat.log_step
#print axioms Irregular.Heat.budget_log
#print axioms Irregular.Heat.local_estimate
#print axioms Irregular.Heat.base_estimate
#print axioms Irregular.Heat.step_estimate
#print axioms Irregular.Heat.global_estimate
#print axioms Irregular.Heat.zero_sum
#print axioms Irregular.Heat.dual_zero
#print axioms Irregular.Heat.centered_law
#print axioms Irregular.Heat.bounded_dual
#print axioms Irregular.Heat.bounded_estimate
#print axioms Irregular.RowModel.physical_convergence
#print axioms Irregular.SequenceLaw.image_full
#print axioms Irregular.SequenceLaw.fiber_full
#print axioms Irregular.Rows.score_crossings
#print axioms Irregular.Rows.physical_crossings
#print axioms Irregular.Rows.conditional_crossings
#print axioms Irregular.Observer.dates_valid
#print axioms Irregular.Observer.dates_sum
#print axioms Irregular.Observer.used_valid
#print axioms Irregular.Observer.dates_disjoint
#print axioms Irregular.Observer.used_sum
#print axioms Irregular.Observer.phase_separation
#print axioms Irregular.Observer.words_iff
#print axioms Irregular.Observer.words_card
#print axioms Irregular.Observer.codes_card
#print axioms Irregular.Observer.digit_error
#print axioms Irregular.Observer.digit_mem
#print axioms Irregular.Observer.step_bound
#print axioms Irregular.Observer.codes_exp
#print axioms Irregular.Observer.long_limit
#print axioms Irregular.Observer.grid_tax
#print axioms Irregular.Observer.offset_mem
#print axioms Irregular.Observer.encode_mem
#print axioms Irregular.Observer.lookup_map
#print axioms Irregular.Observer.decode_spec
#print axioms Irregular.Observer.in_alphabet
#print axioms Irregular.Observer.in_codes
#print axioms Irregular.Observer.buffer_le
#print axioms Irregular.Observer.match_rows
#print axioms Irregular.Observer.lower_delete
#print axioms Irregular.Observer.charge
#print axioms Irregular.Observer.ticket_win
#print axioms Irregular.Observer.observer_separation
#print axioms Irregular.Observer.interval_bound
#print axioms Irregular.Observer.cut_bound
#print axioms Irregular.Observer.avoid
#print axioms Irregular.Observer.away_meas
#print axioms Irregular.Observer.split_first
#print axioms Irregular.Observer.rest_m
#print axioms Irregular.Observer.avoid_physical
#print axioms Irregular.Observer.safe_row
#print axioms Irregular.Observer.protect
#print axioms Irregular.Observer.tail_cost
#print axioms Irregular.Observer.all_intervals
#print axioms Irregular.Observer.regular_ae
#print axioms Irregular.Observer.log_small
#print axioms Irregular.Observer.slopes
#print axioms Irregular.Observer.phase_bound
#print axioms Irregular.Observer.round_safe
#print axioms Irregular.Observer.fine_safe
#print axioms Irregular.Observer.residual_step
#print axioms Irregular.Observer.fine_cost
#print axioms Irregular.Observer.coarse_cost
#print axioms Irregular.Observer.stabilized
#print axioms Irregular.Observer.offset_bound
#print axioms Irregular.Observer.total_bound
#print axioms Irregular.Observer.slab_height
#print axioms Irregular.Observer.residual_bound
#print axioms Irregular.Observer.slab_cap
#print axioms Irregular.Observer.log_diameter
#print axioms Irregular.Observer.report_close
#print axioms Irregular.Observer.physical_fit
#print axioms Irregular.Observer.typical_ae
#print axioms Irregular.Observer.singular_fiber
#print axioms Irregular.Rows.physical_divergence
