import PosteriorOutput
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    {θ : Measure (ℕ → S)} [IsProbabilityMeasure θ] {P : S → S → ℝ}
    {n : ℕ} {E : Set (ℕ → S)}


theorem iterate_cut (hp : transition P θ id id)
    (he : depends id id (Set.Iio n) E) (j : S) (k : ℕ)
    (D : Set (ℕ → S)) (hd : depends id id (Set.Icc n (n+k)) D) :
    θ.real ((E ∩ D) ∩ {y | y n = j}) =
      (θ.real (E ∩ {y | y n = j}) / θ.real {y | y n = j}) * θ.real (D ∩ {y | y n = j}) := by
  let J := {y : ℕ → S | y n = j}
  have hJ : MeasurableSet J := (measurable_pi_apply _) (measurableSet_singleton _)
  let a := θ.real (E ∩ J) / θ.real J
  induction k generalizing D with
  | zero =>
    have hh (x : ℕ → S) (hx : x ∈ J) : x ∈ D ↔ (fun _ => j) ∈ D := by
      apply hd.2
      intro i hi
      have hu : i = n := by simp at hi; exact hi
      subst i
      exact ⟨hx,hx⟩
    rw [Set.inter_assoc]
    by_cases hu : (fun _ => j) ∈ D
    · have h : D ∩ J = J := Set.ext fun x => ⟨fun hx => hx.2,fun hx => ⟨(hh x hx).mpr hu,hx⟩⟩
      change θ.real (E ∩ (D ∩ J)) = a * θ.real (D ∩ J)
      rw [h]
      unfold a
      by_cases hz : θ.real J = 0
      · have hzero : θ.real (E ∩ J) = 0 :=
          le_antisymm ((measureReal_mono Set.inter_subset_right (measure_ne_top _ _)).trans hz.le) measureReal_nonneg
        simp [hzero]
      rw [div_mul_cancel₀ _ hz]
    have h : D ∩ J = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hu ((hh x hx.2).mp hx.1)
    change θ.real (E ∩ (D ∩ J)) = a * θ.real (D ∩ J)
    simp [h]
  | succ k ih =>
    let m := n + k + 1
    have hm : 0 < m := Nat.succ_pos _
    have hx : n < m := by unfold m;omega
    have hI (i : S) : MeasurableSet {y : ℕ → S | y (m-1) = i} :=
      (measurable_pi_apply _) (measurableSet_singleton _)
    change θ.real ((E ∩ D) ∩ J) = a * θ.real (D ∩ J)
    rw [sum_states (μ:=θ) measurable_id m ((he.1.inter hd.1).inter hJ),
      sum_states (μ:=θ) measurable_id m (hd.1.inter hJ),mul_sum]
    refine sum_congr rfl fun u _ => ?_
    let B := (fun x : ℕ → S => Function.update x m u) ⁻¹' D
    have hb : depends id id (Set.Icc n (n+k)) B := by
      refine ⟨(measurable_update'.comp (measurable_id.prodMk measurable_const)) hd.1,?_⟩
      intro x y h
      apply hd.2
      intro i hi
      by_cases hi' : i = m
      · subst i;simp
      have h' : i ∈ Set.Icc n (n+k) := by
        simp only [Set.mem_Icc] at hi ⊢
        unfold m at hi'
        omega
      simp only [id_eq,Function.update_of_ne hi']
      exact h i h'
    let U := {y : ℕ → S | y m = u}
    have heq : D ∩ U = B ∩ U := by
      ext x
      by_cases h : x m = u
      · simp [U,B,← h]
      simp [U,h]
    have hb' : depends id id (Set.Iio m) (B ∩ J) :=
      ⟨hb.1.inter hJ,fun x y h => and_congr
        (hb.2 x y (fun i hi => h i (Nat.lt_succ_of_le hi.2)))
        (show x n = j ↔ y n = j by rw [show x n = y n from (h n hx).2])⟩
    have he' : depends id id (Set.Iio m) E :=
      ⟨he.1,fun x y h => he.2 x y fun i hi => h i (lt_trans (show i < n from hi) hx)⟩
    change θ.real (((E ∩ D) ∩ J) ∩ U) = a * θ.real ((D ∩ J) ∩ U)
    rw [Set.inter_right_comm D J U,heq,← Set.inter_right_comm B J U,
      Set.inter_assoc E D J, Set.inter_assoc E (D ∩ J) U,
      Set.inter_right_comm D J U,heq,← Set.inter_right_comm B J U,
      ← Set.inter_assoc E (B ∩ J) U]
    have hU : MeasurableSet U := (measurable_pi_apply _) (measurableSet_singleton _)
    rw [sum_states (μ:=θ) measurable_id (m-1) ((he.1.inter hb'.1).inter hU),
      sum_states (μ:=θ) measurable_id (m-1) (hb'.1.inter hU),mul_sum]
    refine sum_congr rfl fun i _ => ?_
    let I := {y : ℕ → S | y (m-1) = i}
    have hi : depends id id (Set.Icc n (n+k)) I :=
      ⟨hI i,fun x y h => by
        change x (m-1) = i ↔ y (m-1) = i
        rw [show x (m-1) = y (m-1) from (h (m-1) (by simp [m])).2]⟩
    have hh := ih (B ∩ I) (depends_inter hb hi)
    change θ.real ((E ∩ (B ∩ I)) ∩ J) = a * θ.real ((B ∩ I) ∩ J) at hh
    rw [Set.inter_assoc E (B ∩ I) J, Set.inter_right_comm B I J,← Set.inter_assoc E (B ∩ J) I] at hh
    change θ.real (((E ∩ (B ∩ J)) ∩ U) ∩ I) = a * θ.real (((B ∩ J) ∩ U) ∩ I)
    rw [Set.inter_right_comm _ U I,Set.inter_right_comm (B ∩ J) U I]
    exact (hp m hm _ (depends_inter he' hb') i u).trans (by
      change θ.real ((E ∩ (B ∩ J)) ∩ I) * P i u = _
      rw [hh, mul_assoc]
      exact congrArg (a * ·) (hp m hm _ hb' i u).symm)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    {θ : Measure (ℕ → S)} [IsProbabilityMeasure θ] {P : S → S → ℝ}
    {n : ℕ} {E : Set (ℕ → S)}


theorem screen_transition (hp : transition P θ id id) : screening θ id id := by
  intro n _ E D he hd j
  let J := {y : ℕ → S | y n = j}
  let a := θ.real (E ∩ J) / θ.real J
  have ha : 0 ≤ a := div_nonneg measureReal_nonneg measureReal_nonneg
  let d := dropLetters (A:=S) n
  have hm : Measurable d := Measurable.of_eval fun i => measurable_pi_apply (n+i)
  let R := (θ.restrict (E ∩ J)).map d
  let Q := ENNReal.ofReal a • (θ.restrict J).map d
  have hq : IsFiniteMeasure Q := by
    constructor
    unfold Q
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hh (U : Set (ℕ → S)) (hU : MeasurableSet U) :
      R U = Q U ↔ θ.real ((E ∩ d ⁻¹' U) ∩ J) = a * θ.real (d ⁻¹' U ∩ J) := by
    rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)]
    unfold R Q
    simp only [measureReal_def,Measure.smul_apply,smul_eq_mul,Measure.map_apply hm hU,
      Measure.restrict_apply (hm hU), ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
    rw [← Set.inter_assoc,Set.inter_comm (d ⁻¹' U) E]
  have hc (U : Set (ℕ → S)) (hu : U ∈ measurableCylinders (fun _ : ℕ => S)) : R U = Q U := by
    have hU := MeasurableSet.of_mem_measurableCylinders hu
    obtain ⟨k,_,hk⟩ := past_some hu
    refine (hh U hU).mpr (iterate_cut hp he j k _ ⟨hm hU,?_⟩)
    intro x y h
    apply hk
    intro i hi
    exact (h (n+i) (by simp only [Set.mem_Icc];omega)).2
  have heq : R = Q := ext_of_generate_finite (measurableCylinders (fun _ : ℕ => S))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders hc
    (hc _ (univ_mem_measurableCylinders _))
  let f := fun (y : ℕ → S) (j : ℕ) => y (j-n)
  have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply _
  have ht : d ⁻¹' (f ⁻¹' D) = D := by
    ext y
    apply hd.2
    intro i hi
    simp only [id_eq,f,d,dropLetters,Nat.add_sub_of_le (show n ≤ i from hi),and_self]
  have hu := (hh _ (hf hd.1)).mp (congrArg (fun μ : Measure (ℕ → S) => μ (f ⁻¹' D)) heq)
  rw [ht] at hu
  change θ.real ((E ∩ D) ∩ J) = θ.real (E ∩ J) * (θ.real (D ∩ J)/θ.real J)
  rw [hu]
  unfold a
  ring

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    {θ : Measure (ℕ → S)} [IsProbabilityMeasure θ] {P : S → S → ℝ}
    {n : ℕ} {E : Set (ℕ → S)}


theorem state_floor (hp : transition P θ id id)
    {c : ℝ} (hb : ∀ i j, c ≤ P i j) (hn : 0 < n)
    (he : depends id id (Set.Iio n) E) (j : S) :
    θ.real E * c ≤ θ.real (E ∩ {y | y n = j}) := by
  have hj : MeasurableSet {y : ℕ → S | y n = j} := (measurable_pi_apply n) (measurableSet_singleton _)
  rw [sum_states (μ:=θ) measurable_id (n-1) he.1, sum_mul,
    sum_states (μ:=θ) measurable_id (n-1) (he.1.inter hj)]
  refine sum_le_sum fun i _ => ?_
  rw [Set.inter_right_comm]
  exact (mul_le_mul_of_nonneg_left (hb i j) measureReal_nonneg).trans_eq (hp n hn E he i j).symm

def hit (j : S) (w : ℕ → ℝ) (k : ℕ) (y : ℕ → S) :=
  if y (k+1) = j then w k else 0

def alive (j : S) (w : ℕ → ℝ) (N : ℕ) (k : ℕ) :=
  {y : ℕ → S | ∑ i ∈ range k, hit j w i y ≤ (N:ℝ)}

omit [Fintype S] in
theorem alive_past (j : S) (w : ℕ → ℝ) (N k : ℕ) :
    depends id id (Set.Iio (k+1)) (alive j w N k) := by
  constructor
  · apply measurableSet_le _ measurable_const
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    have ht : MeasurableSet {y : ℕ → S | y (i+1) = j} := (measurable_pi_apply _) (measurableSet_singleton _)
    exact Measurable.ite ht
      measurable_const measurable_const
  intro x y h
  have he : ∑ i ∈ range k, hit j w i x = ∑ i ∈ range k, hit j w i y := by
    refine sum_congr rfl fun i hi => ?_
    unfold hit
    rw [show x (i+1) = y (i+1) from (h _ (Nat.succ_lt_succ (mem_range.mp hi))).1]
  exact iff_of_eq (congrArg (fun r : ℝ => r ≤ N) he)

def charge (j : S) (w : ℕ → ℝ) (N : ℕ) (k : ℕ) :=
  (alive j w N k ∩ {y : ℕ → S | y (k+1) = j}).indicator (fun _ => w k)

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] in
theorem stopped (j : S) (w : ℕ → ℝ) (hw : ∀ k, w k ∈ Set.Icc (0:ℝ) 1)
    (N k : ℕ) (y : ℕ → S) : ∑ i ∈ range k, charge j w N i y ≤ (N:ℝ)+1 := by
  have h (i : ℕ) : charge j w N i y ≤ hit j w i y := by
    by_cases hy : y (i+1) = j
    · by_cases ha : y ∈ alive j w N i <;> simp [charge,hit,ha,hy,(hw i).1]
    simp [charge,hit,hy]
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    rw [sum_range_succ]
    by_cases ha : y ∈ alive j w N k
    · exact add_le_add ((sum_le_sum fun i _ => h i).trans ha)
        ((h k).trans (by unfold hit;split <;> first | exact (hw k).2 | norm_num))
    simpa [charge,ha] using ih

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    {θ : Measure (ℕ → S)} [IsProbabilityMeasure θ] {P : S → S → ℝ}
    {n : ℕ} {E : Set (ℕ → S)}


theorem hits_diverge (hp : transition P θ id id) {c : ℝ} (hc : 0 < c)
    (hb : ∀ i j, c ≤ P i j) (j : S) (w : ℕ → ℝ) (hw : ∀ k, w k ∈ Set.Icc (0:ℝ) 1)
    (hd : ¬ Summable w) :
    ∀ᵐ y ∂θ, ¬ Summable (fun k => hit j w k y) := by
  have h (N : ℕ) : ∀ᵐ y ∂θ, ¬ ∀ k, y ∈ alive j w N k := by
    let E := {y | ∀ k, y ∈ alive j w N k}
    suffices h : θ.real E = 0 by
      simp only [ae_iff,not_not]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
    by_contra hn
    have hz : 0 < θ.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    have ht (k : ℕ) : MeasurableSet (alive j w N k ∩ {y : ℕ → S | y (k+1) = j}) :=
      (alive_past j w N k).1.inter (show MeasurableSet {y : ℕ → S | y (k+1) = j} from (measurable_pi_apply _) (measurableSet_singleton _))
    have hi (k : ℕ) : Integrable (charge j w N k) θ :=
      (integrable_const _).indicator (ht k)
    have hl (k : ℕ) : θ.real E * c * w k ≤ ∫ y, charge j w N k y ∂θ := by
      unfold charge
      rw [integral_indicator (ht k),setIntegral_const,smul_eq_mul]
      have hle := measureReal_mono (μ:=θ) (show E ⊆ alive j w N k from fun _ hy => hy k) (measure_ne_top _ _)
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hle hc.le).trans
        (state_floor hp hb (Nat.succ_pos _) (alive_past j w N k) j)) (hw k).1
    apply hd
    refine summable_of_sum_range_le (c:=((N:ℝ)+1)/(θ.real E * c)) (fun k => (hw k).1) fun k => ?_
    rw [le_div_iff₀ (mul_pos hz hc),mul_comm,mul_sum]
    refine (sum_le_sum (fun i _ => hl i)).trans ?_
    rw [← integral_finsetSum (range k) (fun i _ => hi i)]
    exact (integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const _)
      (fun y => stopped j w hw N k y)).trans_eq (by simp)
  filter_upwards [ae_all_iff.mpr h] with y hy hsum
  obtain ⟨N,hN⟩ := exists_nat_gt (∑' k, hit j w k y)
  refine hy N fun k => (hsum.sum_le_tsum (range k) ?_).trans hN.le
  intro i _
  unfold hit
  split <;> first | exact (hw i).1 | exact le_rfl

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


variable [MeasurableSpace κ] [StandardBorelSpace κ]

theorem cubic_bounds (i : S) (j : ℕ) :
    collision (repack p M i) j ∈ Set.Icc (0:ℝ) 1 := by
  rw [← cube_mean]
  refine ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  have hb (x : ℝ) : |cellSize (repack p M i) j ((repack p M i j).g x) ^ 2| ≤ 1 := by
    have h : cellSize (repack p M i) j ((repack p M i j).g x) ≤ 1 := measureReal_le_one
    have h' : 0 ≤ cellSize (repack p M i) j ((repack p M i j).g x) := measureReal_nonneg
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hf := bounded_int (M i) (bin_m (repack p M i j) (fun t => cellSize (repack p M i) j t ^ 2)) hb
  exact (integral_mono hf (integrable_const (1:ℝ)) (fun x => (le_abs_self _).trans (hb x))).trans_eq (by simp)

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    {θ : Measure (ℕ → S)} [IsProbabilityMeasure θ] {P : S → S → ℝ}

theorem one_state (hp : transition P θ id id) {c : ℝ} (hc : 0 < c)
    (hb : ∀ i j, c ≤ P i j) (s : S) (hd : ¬ Summable (collision (repack p M s))) :
    ∀ᵐ y ∂θ, ¬ Summable (costs p M y) := by
  let w := fun k => collision (repack p M s) (k+1)
  have hw (k : ℕ) : w k ∈ Set.Icc (0:ℝ) 1 := cubic_bounds p M _ _
  have hn : ¬ Summable w := fun h => hd ((summable_nat_add_iff 1).mp h)
  filter_upwards [hits_diverge hp hc hb s w hw hn] with y hy hs
  apply hy
  refine Summable.of_nonneg_of_le ?_ ?_ ((summable_nat_add_iff 1).mpr hs)
  · intro k
    unfold hit
    split <;> first | exact (hw k).1 | exact le_rfl
  intro k
  by_cases h : y (k+1) = s
  · unfold hit
    rw [ite_eq_left h]
    exact le_of_eq (congrArg (fun i => collision (repack p M i) (k+1)) h.symm)
  unfold hit
  rw [ite_eq_right h]
  exact (cubic_bounds p M (y (k+1)) (k+1)).1

theorem cubic_iff (hp : transition P θ id id) {c : ℝ} (hc : 0 < c)
    (hb : ∀ i j, c ≤ P i j) :
    ∀ᵐ y ∂θ, Summable (costs p M y) ↔ ∀ s, Summable (collision (repack p M s)) := by
  filter_upwards [ae_all_iff.mpr fun s : S => ae_all_iff.mpr fun h : ¬ Summable (collision (repack p M s)) =>
    one_state p M hp hc hb s h] with y hy
  refine ⟨fun hs s => Classical.byContradiction fun hn => hy s hn hs,fun ht => ?_⟩
  have hu : Summable (fun j => ∑ i, collision (repack p M i) j) :=
    summable_sum (s:=univ) (f:=fun i => collision (repack p M i)) (fun i _ => ht i)
  exact Summable.of_nonneg_of_le (fun j => (cubic_bounds p M (y j) j).1)
    (fun j => single_le_sum (f:=fun i => collision (repack p M i) j)
      (fun i _ => (cubic_bounds p M i j).1) (mem_univ (y j))) hu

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

theorem markov_one_state
    (l : BandLaw m) (L : ∀ i, BandLaw (M i)) (ha : ∀ i, M i ≪ m)
    {P : S → S → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (hp : transition P θ id id)
    (s : S) (hd : ¬ Summable (collision (repack p M s))) :
    ∀ᵐ w ∂reportsLaw p M θ, trivialTail ((givenReports p M θ b O hq μ w).map Prod.snd) := by
  exact state_divergent p M θ b O hq μ l L ha hc hb
    hp (screen_transition hp) (one_state p M hp hc (fun i j => (hb i j).1) s hd)

theorem markov_reset_series
    (l : BandLaw m) (L : ∀ i, BandLaw (M i)) (ha : ∀ i, M i ≪ m)
    {P : S → S → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (hp : transition P θ id id)
    (r : Resets) {C : ℝ} (hC : 0 < C) (hn : countCap p r C)
    (hd : ¬ Summable fun k => exp (-2*r.g (r.s k))) :
    ∀ᵐ w ∂reportsLaw p M θ, trivialTail ((givenReports p M θ b O hq μ w).map Prod.snd) := by
  exact state_count p M θ b O hq μ l L ha hc hb
    hp (screen_transition hp) r hC hn hd

theorem markov_centered_limit
    (l : BandLaw m) (ha : ∀ i, M i ≪ m)
    {P : S → S → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ i j, c ≤ P i j ∧ P i j ≤ 1)
    (hp : transition P θ id id) :
    ∀ᵐ w ∂reportsLaw p M θ, ∀ (d : ℕ → ℝ) (L : Scales → ℝ), Measurable L →
      (∀ᵐ z ∂givenReports p M θ b O hq μ w, centered d L z.1.1) →
      (givenReports p M θ b O hq μ w).map (fun z => z.1.2+L z.1.1) ≪ volume ∧
      ∀ U : Set (Letters A), InCompletedTail ((givenReports p M θ b O hq μ w).map Prod.snd) U →
        ∃ E : Set ℝ, MeasurableSet E ∧
          {z : Physical A | z.1.2+L z.1.1 ∈ E} =ᵐ[givenReports p M θ b O hq μ w] Prod.snd ⁻¹' U := by
  exact state_upper p M θ b O hq μ l ha hc hb
    hp (screen_transition hp)

end Irregular.Posterior
end
end
#print axioms Irregular.Posterior.iterate_cut
#print axioms Irregular.Posterior.screen_transition
#print axioms Irregular.Posterior.state_floor
#print axioms Irregular.Posterior.alive_past
#print axioms Irregular.Posterior.stopped
#print axioms Irregular.Posterior.hits_diverge
#print axioms Irregular.Posterior.cubic_bounds
#print axioms Irregular.Posterior.one_state
#print axioms Irregular.Posterior.cubic_iff
#print axioms Irregular.Posterior.markov_one_state
#print axioms Irregular.Posterior.markov_reset_series
#print axioms Irregular.Posterior.markov_centered_limit
