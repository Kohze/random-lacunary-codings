import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace Lacunary

variable {Ω : Type*}

def walkState (Z : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :=
  (∑ i ∈ Finset.range j, Z i ω) / √(j:ℝ)

def surviving (Z : ℕ → Ω → ℝ) (b : ℕ → ℝ) (l j : ℕ) : Set Ω :=
  {ω | ∀ i ∈ Finset.Icc l j, walkState Z i ω ≤ b i}

theorem walkState_update (Z : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :
    let h := 1/√((j:ℝ)+1)
    walkState Z (j+1) ω = √(1-h^2)*walkState Z j ω + h*Z j ω := by
  dsimp only [walkState]
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, div_pow, one_pow,
    sq_sqrt (by positivity), show (1:ℝ) - 1/((j:ℝ)+1) = j/((j:ℝ)+1) by
      field_simp; ring, sqrt_div (Nat.cast_nonneg j)]
  by_cases hj : j = 0
  · simp [hj]
  have h : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  field_simp

theorem surviving_succ (Z : ℕ → Ω → ℝ) (b : ℕ → ℝ) {l j : ℕ} (h : l ≤ j+1) :
    surviving Z b l (j+1) = surviving Z b l j ∩
      {ω | walkState Z (j+1) ω ≤ b (j+1)} := by
  ext ω
  simp only [surviving, mem_inter_iff, mem_ofPred_eq, Finset.mem_Icc]
  constructor
  · intro a
    exact ⟨fun i hi => a i ⟨hi.1, hi.2.trans (Nat.le_succ _)⟩, a _ ⟨h,le_rfl⟩⟩
  · rintro ⟨a,c⟩ i hi
    rcases Nat.eq_or_lt_of_le hi.2 with rfl | he
    · exact c
    · exact a i ⟨hi.1,Nat.le_of_lt_succ he⟩

variable [mΩ : MeasurableSpace Ω]

private theorem walkState_prefix (Z : ℕ → Ω → ℝ) (j : ℕ)
    (hm : ∀ i < j, Measurable (Z i)) : Measurable (walkState Z j) :=
  (Finset.measurable_fun_sum _ (fun i hi => hm i (Finset.mem_range.mp hi))).div_const _

private theorem surviving_prefix (Z : ℕ → Ω → ℝ) (b : ℕ → ℝ) (l j : ℕ)
    (hm : ∀ i < j, Measurable (Z i)) : MeasurableSet (surviving Z b l j) := by
  have he : surviving Z b l j =
      ⋂ i, ⋂ _ : i ∈ Finset.Icc l j, {ω | walkState Z i ω ≤ b i} := by
    ext ω
    simp [surviving]
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
  exact measurableSet_le (walkState_prefix Z i
    (fun k hk => hm k (hk.trans_le (Finset.mem_Icc.mp hi).2))) measurable_const

theorem walkState_measurable (Z : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Z i)) (j : ℕ) :
    Measurable (walkState Z j) := walkState_prefix Z j (fun i _ => hm i)

theorem surviving_measurable (Z : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Z i))
    (b : ℕ → ℝ) (l j : ℕ) : MeasurableSet (surviving Z b l j) :=
  surviving_prefix Z b l j (fun i _ => hm i)

theorem walkState_bound (P : Measure Ω) (Z : ℕ → Ω → ℝ) {R : ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂P, |Z i ω| ≤ R) (j : ℕ) :
    ∀ᵐ ω ∂P, |walkState Z j ω| ≤ R*√(j:ℝ) := by
  filter_upwards [ae_all_iff.mpr hb] with ω hω
  by_cases hj : j = 0
  · simp [walkState,hj]
  have h : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  rw [walkState, abs_div, abs_of_pos (sqrt_pos_of_pos h), div_le_iff₀ (sqrt_pos_of_pos h),
    mul_assoc,← sq,sq_sqrt h.le]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _)
    (le_trans (Finset.sum_le_sum (fun i _ => hω i)) ?_)
  simp [mul_comm]

theorem surviving_indep (P : Measure Ω) (Z : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (b : ℕ → ℝ) (l j : ℕ) :
    IndepFun (fun ω => (walkState Z j ω, (surviving Z b l j).indicator (fun _ => (1:ℝ)) ω))
      (Z j) P := by
  let M (i : ℕ) := (inferInstance : MeasurableSpace ℝ).comap (Z i)
  let m := ⨆ i ∈ Iio j, M i
  have hz (i : ℕ) (hi' : i < j) : Measurable[m] (Z i) :=
    measurable_iff_comap_le.mpr (le_iSup_of_le i
      (le_iSup_of_le (show i ∈ Iio j from hi') le_rfl))
  have hw : Measurable[m] (walkState Z j) := @walkState_prefix _ m Z j hz
  have hs : MeasurableSet[m] (surviving Z b l j) := @surviving_prefix _ m Z b l j hz
  have hf : Measurable[m] (fun ω => (walkState Z j ω,
      (surviving Z b l j).indicator (fun _ => (1:ℝ)) ω)) := hw.prodMk ((measurable_const (a := (1:ℝ))).indicator hs)
  have hle : ∀ i, M i ≤ mΩ := fun i => (hm i).comap_le
  have hind : iIndep M P := (iIndepFun_iff_iIndep _ _ _).mp hi
  have hd : Disjoint (Iio j) ({j} : Set ℕ) := by simp
  have hp : Indep m (M j) P := by simpa [m] using indep_iSup_of_disjoint hle hind hd
  apply (Indep_iff _ _ P).mpr
  exact fun s t h₁ h₂ => (Indep_iff _ _ P).mp hp s t (hf.comap_le s h₁) h₂

end Lacunary
