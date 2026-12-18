import PosteriorCenter
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.SubGaussian
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {S : Type*} [Fintype S] {T : Mixing S}

structure Equilibrium (T : Mixing S) where
  wt : S → ℝ
  nonneg : ∀ i, 0 ≤ wt i
  mass : ∑ i, wt i = 1
  inv : ∀ j, ∑ i, wt i * T.P i j = wt j

namespace Equilibrium
variable (p : Equilibrium T)

def avg (f : S → ℝ) := ∑ i, p.wt i * f i

theorem avg_const (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [avg,← sum_mul,p.mass,one_mul]

theorem avg_act (f : S → ℝ) : p.avg (T.act f) = p.avg f := by
  unfold avg Mixing.act
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_mul,p.inv]

theorem avg_bound {f : S → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ b) : |p.avg f| ≤ b := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ)
    (g:=fun i => p.wt i * b) fun i _ => ?_).trans_eq (p.avg_const b))
  rw [abs_mul,abs_of_nonneg (p.nonneg i)]
  exact mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

theorem avg_walk (f : S → ℝ) (k : ℕ) : p.avg (T.walk f k) = p.avg f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Mixing.walk,p.avg_act,ih]

variable {f : S → ℝ}

theorem decay (hz : p.avg f = 0) {B : ℝ} (hf : ∀ i, |f i| ≤ B) (k : ℕ) (i : S) :
    |T.walk f k i| ≤ T.rate^k*(2*B) := by
  have he : p.avg (fun j => T.walk f k i - T.walk f k j) = T.walk f k i := by
    unfold avg
    simp only [mul_sub,sum_sub_distrib]
    rw [← sum_mul,p.mass,one_mul]
    exact sub_eq_self.mpr ((p.avg_walk f k).trans hz)
  have h := p.avg_bound (f:=fun j => T.walk f k i - T.walk f k j) (T.walk_bound hf k i)
  rwa [he] at h

theorem walk_sum (hz : p.avg f = 0) (i : S) : Summable (fun k => T.walk f k i) := by
  obtain ⟨B,hB⟩ := (Set.finite_range fun j => |f j|).bddAbove
  refine ((summable_geometric_of_lt_one T.rate_nn T.rate_lt).mul_right (2*B)).of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs]
  exact p.decay hz (fun j => hB (Set.mem_range_self j)) k i

end Equilibrium
end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {S : Type*} [Fintype S] {T : Mixing S}

namespace Equilibrium
variable (p : Equilibrium T) {f : S → ℝ}


def lag (f : S → ℝ) (k : ℕ) := p.avg (fun i => f i*T.walk f k i)

def potential (T : Mixing S) (f : S → ℝ) (i : S) := ∑' k, T.walk f k i

theorem lag_sum (hz : p.avg f = 0) : Summable (p.lag f) :=
  summable_sum (s:=univ) (f:=fun i k => p.wt i*(f i*T.walk f k i))
    fun i _ => ((p.walk_sum hz i).mul_left (f i)).mul_left (p.wt i)

theorem lag_decay (hz : p.avg f = 0) {B : ℝ} (hf : ∀ i, |f i| ≤ B) (k : ℕ) :
    |p.lag f k| ≤ B*(T.rate^k*(2*B)) := by
  apply p.avg_bound
  intro i
  rw [abs_mul]
  exact mul_le_mul (hf i) (p.decay hz hf k i) (abs_nonneg _) ((abs_nonneg _).trans (hf i))

theorem potential_step (hz : p.avg f = 0) (i : S) :
    potential T f i = f i + T.act (potential T f) i := by
  unfold potential
  rw [(p.walk_sum hz i).tsum_eq_zero_add]
  congr 1
  simp only [Mixing.walk,Mixing.act]
  rw [Summable.tsum_finsetSum (fun j _ => (p.walk_sum hz j).mul_left _)]
  exact sum_congr rfl fun j _ => tsum_mul_left

theorem sum_lag (hz : p.avg f = 0) :
    ∑' k, p.lag f k = p.avg (fun i => f i * potential T f i) := by
  unfold lag avg
  rw [Summable.tsum_finsetSum (fun i _ => ((p.walk_sum hz i).mul_left (f i)).mul_left (p.wt i))]
  refine sum_congr rfl fun i _ => ?_
  rw [tsum_mul_left,tsum_mul_left]
  rfl

theorem energy_formula (hz : p.avg f = 0) :
    p.lag f 0 + 2*∑' k, p.lag f (k+1) =
      p.avg (fun i => potential T f i ^ 2 - T.act (potential T f) i ^ 2) := by
  have ht := p.sum_lag hz
  rw [(p.lag_sum hz).tsum_eq_zero_add] at ht
  suffices he : 2*p.avg (fun i => f i * potential T f i) - p.lag f 0 =
      p.avg (fun i => potential T f i ^ 2 - T.act (potential T f) i ^ 2) by linarith
  unfold lag avg
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [p.potential_step hz i,Mixing.walk]
  ring

end Equilibrium
end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {S : Type*} [Fintype S] {T : Mixing S}

namespace Equilibrium
variable (p : Equilibrium T) {f : S → ℝ}


theorem row_energy (T : Mixing S) (u : S → ℝ) (i : S) :
    T.act u i ^ 2 ≤ T.act (fun j => u j ^ 2) i := by
  let a := T.act u i
  have he : 0 ≤ ∑ j, T.P i j * (u j - a)^2 := sum_nonneg fun j _ =>
    mul_nonneg (T.pos.le.trans (T.lo i j)) (sq_nonneg _)
  have hh (j : S) : T.P i j * (u j - a)^2 =
      T.P i j * u j ^ 2 - T.P i j * u j * (2*a) + T.P i j * a ^ 2 := by ring
  simp_rw [hh] at he
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,T.prob] at he
  change 0 ≤ T.act (fun j => u j ^ 2) i - a * (2*a) + 1*a^2 at he
  change a^2 ≤ _
  linarith

theorem state_variance_nn (hz : p.avg f = 0) :
    0 ≤ p.lag f 0 + 2*∑' k, p.lag f (k+1) := by
  rw [p.energy_formula hz]
  let u := potential T f
  have h := p.avg_act (fun i => u i ^ 2)
  unfold avg at *
  simp only [mul_sub,sum_sub_distrib]
  apply sub_nonneg.mpr
  refine le_trans ?_ h.le
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row_energy T u i) (p.nonneg i)

theorem var_positive (hz : p.avg f = 0) {v : S → ℝ} (hv : ∀ i, 0 < v i) :
    0 < p.avg v + p.lag f 0 + 2*∑' k, p.lag f (k+1) := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ v ⟨T.o,mem_univ _⟩
  have h : v i ≤ p.avg v :=
    (p.avg_const (v i)).symm.trans_le (sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hi j hj) (p.nonneg j))
  linarith [hv i,p.state_variance_nn hz]

end Equilibrium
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
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {T : Mixing S} (p : Equilibrium T)

def starts := ∀ i : S, θ.real {y | y 0 = i} = p.wt i

theorem marginal (hp : transition T.P θ id id) (h0 : starts θ p) (n : ℕ) (j : S) :
    θ.real {y | y n = j} = p.wt j := by
  induction n generalizing j with
  | zero => exact h0 j
  | succ n ih =>
    have hm : MeasurableSet {y : ℕ → S | y (n+1) = j} :=
      (measurable_pi_apply _) (measurableSet_singleton _)
    have ht : depends (id : (ℕ → S) → ℕ → S) id (Set.Iio (n+1)) Set.univ :=
      ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩
    rw [sum_states (μ:=θ) measurable_id n hm,← p.inv j]
    refine sum_congr rfl fun i _ => ?_
    have h := hp (n+1) (Nat.succ_pos _) _ ht i j
    simp only [Set.univ_inter,id_eq,Nat.add_sub_cancel,ih] at h
    rw [Set.inter_comm]
    exact h

theorem equilibrium_mean (hp : transition T.P θ id id) (h0 : starts θ p) (n : ℕ) (g : S → ℝ) :
    (∫ z, g (z.1 n) ∂θ ⊗ₘ source M) = p.avg g := by
  have h := state_integral M θ n g Set.univ
  rw [Measure.restrict_univ] at h
  rw [h]
  have hf : MeasurePreserving Prod.fst (θ ⊗ₘ source M) θ :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  refine sum_congr rfl fun i _ => ?_
  have hm : MeasurableSet {y : ℕ → S | y n = i} := (measurable_pi_apply _) (measurableSet_singleton _)
  rw [Set.univ_inter,← marginal θ p hp h0 n i]
  exact congrArg (fun a => a.toReal * g i) (hf.measure_preimage hm.nullMeasurableSet)

theorem weighted_step {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : MeasurableSpace Ω} (hle : F ≤ m) {X Y G : Ω → ℝ}
    (hx : Integrable X μ) (hy : Integrable Y μ) (hm : StronglyMeasurable[F] Y)
    (he : ∀ E, MeasurableSet[F] E → (∫ z in E, X z ∂μ) = ∫ z in E, Y z ∂μ)
    (hg : StronglyMeasurable[F] G) (hi : Integrable (G * X) μ) :
    (∫ z, G z * X z ∂μ) = ∫ z, G z * Y z ∂μ := by
  have ha := ae_eq_condExp_of_forall_setIntegral_eq hle hx (fun _ _ _ => hy.integrableOn)
    (fun E hE _ => (he E hE).symm) hm.aestronglyMeasurable
  refine (integral_condExp hle (f:=G * X) (μ:=μ)).symm.trans (integral_congr_ae ?_)
  exact (condExp_mul_of_stronglyMeasurable_left hg hi hx).trans ((EventuallyEq.refl _ G).mul ha.symm)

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
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {T : Mixing S} (p : Equilibrium T)

variable {G : ℝ → ℝ} {B : ℝ}

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem shift_walk (T : Mixing S) (f : S → ℝ) (k : ℕ) :
    T.walk (T.act f) k = T.walk f (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Mixing.walk,ih];rfl

theorem state_forward (hp : transition T.P θ id id) (n k : ℕ) (g : S → ℝ)
    {E : Set (Scene S)} (he : MeasurableSet[history S n] E) :
    (∫ z in E, g (z.1 (n+k)) ∂θ ⊗ₘ source M) =
      ∫ z in E, T.walk g k (z.1 n) ∂θ ⊗ₘ source M := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    have he' := (history S).mono (Nat.le_add_right n k) E he
    rw [← add_assoc,state_predict M θ T hp (n+k) g he',ih (T.act g),shift_walk]

def profile (G : ℝ → ℝ) (i : S) := ∫ u, G u ∂M i

theorem emit_forward (hp : transition T.P θ id id)
    (hg : Measurable G) (hb : ∀ u, |G u| ≤ B) (n k : ℕ)
    {E : Set (Scene S)} (he : MeasurableSet[history S n] E) :
    (∫ z in E, G (z.2 (n+k+1)) ∂θ ⊗ₘ source M) =
      ∫ z in E, T.walk (profile M G) (k+1) (z.1 n) ∂θ ⊗ₘ source M := by
  have he' := (history S).mono (Nat.le_add_right n k) E he
  exact (emission_predict M θ he' hg hb).trans (state_forward M θ hp n (k+1) (profile M G) he)

theorem future_product (hp : transition T.P θ id id)
    (hg : Measurable G) (hb : ∀ u, |G u| ≤ B) (n k : ℕ) :
    (∫ z, G (z.2 n) * G (z.2 (n+k+1)) ∂θ ⊗ₘ source M) =
      ∫ z, G (z.2 n) * T.walk (profile M G) (k+1) (z.1 n) ∂θ ⊗ₘ source M := by
  have hi : Integrable (fun z : Scene S => G (z.2 (n+k+1))) (θ ⊗ₘ source M) :=
    bounded_int _ (hg.comp ((measurable_pi_apply _).comp measurable_snd)) (fun _ => hb _)
  let f := T.walk (profile M G) (k+1)
  have ha : Measurable[history S n] (fun z : Scene S => f (z.1 n)) :=
    (measurable_of_countable f).comp (state_m n)
  have hm : Measurable[history S n] (fun z : Scene S => G (z.2 n)) := hg.comp (current_m n)
  refine weighted_step _ ((history S).le n) hi (state_int M θ n f) ha.stronglyMeasurable
    (fun _ he => emit_forward M θ hp hg hb n k he) hm.stronglyMeasurable ?_
  exact hi.bdd_mul (hm.mono ((history S).le _) le_rfl).aestronglyMeasurable
    (c:=B) (ae_of_all _ fun _ => by rw [Real.norm_eq_abs];exact hb _)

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
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {T : Mixing S} (p : Equilibrium T)

variable {G : ℝ → ℝ} {B : ℝ}

theorem profile_mul (hp : transition T.P θ id id) (h0 : starts θ p)
    (hg : Measurable G) (hb : ∀ u, |G u| ≤ B) (n : ℕ) (g : S → ℝ) :
    (∫ z, G (z.2 n)*g (z.1 n) ∂θ ⊗ₘ source M) = p.avg (fun i => profile M G i * g i) := by
  have hm : Measurable (fun z : Scene S => G (z.2 n)) :=
    hg.comp ((measurable_pi_apply n).comp measurable_snd)
  have hi := (state_int M θ n g).bdd_mul hm.aestronglyMeasurable (c:=B)
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs];exact hb _)
  rw [← equilibrium_mean M θ p hp h0 n _,Measure.integral_compProd hi,
    Measure.integral_compProd (state_int M θ n (fun i => profile M G i * g i))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hf : MeasurePreserving (fun x : Scales => x n) (source M y) (M (y n)) :=
    measurePreserving_eval_infinitePi (fun i => M (y i)) _
  have he := integral_map (μ:=source M y) hf.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hf.map_eq] at he
  change (∫ x, G (x n)*g (y n) ∂source M y) = ∫ _x, profile M G (y n)*g (y n) ∂source M y
  rw [integral_mul_const,integral_const,probReal_univ,one_smul,← he]
  rfl

theorem profile_mean (hp : transition T.P θ id id) (h0 : starts θ p)
    (hg : Measurable G) (hb : ∀ u, |G u| ≤ B) (n : ℕ) :
    (∫ z, G (z.2 n) ∂θ ⊗ₘ source M) = p.avg (profile M G) := by
  simpa only [mul_one] using profile_mul M θ p hp h0 hg hb n (fun _ => 1)

theorem emitted_lag (hp : transition T.P θ id id) (h0 : starts θ p)
    (hg : Measurable G) (hb : ∀ u, |G u| ≤ B) (n k : ℕ) :
    (∫ z, G (z.2 n) * G (z.2 (n+k+1)) ∂θ ⊗ₘ source M) = p.lag (profile M G) (k+1) :=
  (future_product M θ hp hg hb n k).trans
    (profile_mul M θ p hp h0 hg hb n (T.walk (profile M G) (k+1)))

theorem emitted_sq (hp : transition T.P θ id id) (h0 : starts θ p)
    (hg : Measurable G) (hb : ∀ u, |G u| ≤ B) (n : ℕ) :
    (∫ z, G (z.2 n)^2 ∂θ ⊗ₘ source M) =
      p.avg (fun i => variance G (M i)) + p.lag (profile M G) 0 := by
  have hs (u : ℝ) : |(fun x => G x ^ 2) u| ≤ B^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb u) _
  rw [profile_mean M θ p hp h0 (show Measurable (fun x => G x ^ 2) by fun_prop) hs]
  unfold Equilibrium.lag Equilibrium.avg
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have ht : MemLp G 2 (M i) := MemLp.of_bound hg.aestronglyMeasurable B
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs];exact hb _)
  dsimp only [profile,Mixing.walk]
  rw [variance_eq_sub ht]
  simp only [Pi.pow_apply]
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
open scoped Topology

variable {S : Type*} [MeasurableSpace S]
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {T : Mixing S} (p : Equilibrium T)


def drift := p.avg (profile M log)

structure Centered (M : S → Measure ℝ) (χ : ℝ) where
  G : ℝ → ℝ
  B : ℝ
  hm : Measurable G
  hb : ∀ u, |G u| ≤ B
  he : ∀ i, ∀ᵐ u ∂M i, G u = log u - χ

omit [MeasurableSpace S] [MeasurableSingletonClass S] [∀ i, IsProbabilityMeasure (M i)] in
theorem center_exists (L : ∀ i, BandLaw (M i)) (χ : ℝ) : Nonempty (Centered M χ) := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => (L i).H)).bddAbove
  let G := fun x : ℝ => if |log x| ≤ b then log x - χ else 0
  refine ⟨G,|b|+|χ|,?_,?_,?_⟩
  · exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_log)
      measurable_const) (measurable_log.sub_const _) measurable_const
  · intro u
    unfold G
    split
    · rename_i h
      exact (abs_sub _ _).trans (add_le_add_left (h.trans (le_abs_self _)) _)
    · rw [abs_zero]
      positivity
  · intro i
    filter_upwards [(L i).positive] with x hx
    exact ite_eq_left (hx.2.trans (hb (Set.mem_range_self i)))

variable {M} {χ : ℝ}

omit [IsProbabilityMeasure θ] in
theorem Centered.path (e : Centered M χ) (n : ℕ) :
    ∀ᵐ z ∂θ ⊗ₘ source M, e.G (z.2 n) = log (z.2 n) - χ := by
  apply Measure.ae_compProd_of_ae_ae
  · exact measurableSet_eq_fun (e.hm.comp ((measurable_pi_apply n).comp measurable_snd))
      ((measurable_log.comp ((measurable_pi_apply n).comp measurable_snd)).sub_const _)
  refine ae_of_all _ fun y => ?_
  exact (measurePreserving_eval_infinitePi (fun i => M (y i)) n).quasiMeasurePreserving.ae
    (e.he (y n))

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] in
theorem Centered.pos (e : Centered M χ) (L : ∀ i, BandLaw (M i)) (i : S) :
    0 < variance e.G (M i) := by
  apply lt_of_le_of_ne (variance_nonneg _ _)
  intro h
  have ht : MemLp e.G 2 (M i) := MemLp.of_bound e.hm.aestronglyMeasurable e.B
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs];exact e.hb _)
  have hn := shifted_log_avoids (L i) (measurableSet_singleton (∫ x, e.G x ∂M i))
    (measure_singleton _) (-χ)
  obtain ⟨x,hx,hg,ha⟩ := (hn.and ((e.he i).and
    (ae_eq_integral_of_variance_eq_zero ht h.symm))).exists
  apply hx
  rw [← sub_eq_add_neg,← hg]
  exact ha

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem Centered.zero (e : Centered M (drift M p)) (L : ∀ i, BandLaw (M i)) :
    p.avg (profile M e.G) = 0 := by
  have h (i : S) : profile M e.G i = profile M log i - drift M p := by
    unfold profile
    rw [integral_congr_ae (e.he i),integral_sub (mean_int (L i)) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  unfold Equilibrium.avg
  simp_rw [h,mul_sub]
  rw [sum_sub_distrib,← sum_mul,p.mass,one_mul]
  exact sub_self _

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
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {T : Mixing S} (p : Equilibrium T)


def logAt (n : ℕ) (z : Scene S) := log (z.2 n)

def autoCov (n k : ℕ) := covariance (logAt (S:=S) n) (logAt (n+k+1)) (θ ⊗ₘ source M)

def asymVar (n : ℕ) := variance (logAt n) (θ ⊗ₘ source M) + 2*∑' k, autoCov M θ n k

variable {M} (hp : transition T.P θ id id) (h0 : starts θ p)
    (L : ∀ i, BandLaw (M i)) (e : Centered M (drift M p))

theorem Centered.int (n : ℕ) : Integrable (fun z : Scene S => e.G (z.2 n)) (θ ⊗ₘ source M) :=
  bounded_int _ (e.hm.comp ((measurable_pi_apply _).comp measurable_snd)) (fun _ => e.hb _)

include hp h0 L e in
theorem mean_logAt (n : ℕ) : (∫ z, logAt n z ∂θ ⊗ₘ source M) = drift M p := by
  have h : logAt n =ᵐ[θ ⊗ₘ source M] (fun z => e.G (z.2 n) + drift M p) := by
    filter_upwards [e.path θ n] with z hz
    exact (sub_add_cancel _ _).symm.trans (congrArg (· + drift M p) hz.symm)
  rw [integral_congr_ae h,integral_add (e.int θ p n) (integrable_const _),
    profile_mean M θ p hp h0 e.hm e.hb n,e.zero p L,integral_const,probReal_univ,one_smul,zero_add]

include hp h0 L e in
theorem log_cov (n k : ℕ) : autoCov M θ n k = p.lag (profile M e.G) (k+1) := by
  rw [autoCov,covariance,mean_logAt θ p hp h0 L e,mean_logAt θ p hp h0 L e,
    ← emitted_lag M θ p hp h0 e.hm e.hb n k]
  refine integral_congr_ae ?_
  filter_upwards [e.path θ n,e.path θ (n+k+1)] with z h1 h2
  exact congrArg₂ (· * ·) h1.symm h2.symm

include hp h0 L e in
theorem log_var (n : ℕ) : variance (logAt n) (θ ⊗ₘ source M) =
    p.avg (fun i => variance e.G (M i)) + p.lag (profile M e.G) 0 := by
  have hm : Measurable (logAt (S:=S) n) :=
    measurable_log.comp ((measurable_pi_apply n).comp measurable_snd)
  rw [variance_eq_integral hm.aemeasurable,mean_logAt θ p hp h0 L e,
    ← emitted_sq M θ p hp h0 e.hm e.hb n]
  refine integral_congr_ae ?_
  filter_upwards [e.path θ n] with z hz
  exact congrArg (· ^ 2) hz.symm


include hp h0 L in
theorem positive_variance :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (∫ z, logAt n z ∂θ ⊗ₘ source M) = drift M p ∧
      (∀ k, |autoCov M θ n k| ≤ C*T.rate^k) ∧ Summable (autoCov M θ n) ∧
      asymVar M θ n = asymVar M θ 0 ∧ 0 < asymVar M θ n := by
  obtain ⟨d⟩ := center_exists M L (drift M p)
  let f := profile M d.G
  have hz : p.avg f = 0 := d.zero p L
  obtain ⟨B,hB⟩ := (Set.finite_range fun i => |f i|).bddAbove
  have hf (i : S) := hB (Set.mem_range_self i)
  refine ⟨2*B^2,by positivity,fun n => ⟨mean_logAt θ p hp h0 L d n,?_,?_,?_,?_⟩⟩
  · intro k
    rw [log_cov θ p hp h0 L d]
    refine (p.lag_decay hz hf (k+1)).trans ?_
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_left T.rate_lt.le
      (mul_nonneg (sq_nonneg B) (pow_nonneg T.rate_nn k))
    linarith
  · rw [show autoCov M θ n = (fun k => p.lag f (k+1)) from funext (log_cov θ p hp h0 L d n)]
    exact (summable_nat_add_iff 1).mpr (p.lag_sum hz)
  · simp only [asymVar,log_cov θ p hp h0 L d,log_var θ p hp h0 L d]
  · simp only [asymVar,log_cov θ p hp h0 L d,log_var θ p hp h0 L d]
    exact p.var_positive hz (d.pos L)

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
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {T : Mixing S} (p : Equilibrium T)


def logBlock (n m : ℕ) : Scene S → ℝ := ∑ i ∈ range m, logAt (n+i)

variable {M} (hp : transition T.P θ id id) (h0 : starts θ p)
    (L : ∀ i, BandLaw (M i))

include L in
theorem log_lp (n : ℕ) : MemLp (logAt n) 2 (θ ⊗ₘ source M) := by
  obtain ⟨d⟩ := center_exists M L 0
  have h : Measurable (logAt (S:=S) n) :=
    measurable_log.comp ((measurable_pi_apply n).comp measurable_snd)
  apply MemLp.of_bound h.aestronglyMeasurable d.B
  filter_upwards [d.path θ n] with z hz
  rw [Real.norm_eq_abs,logAt,← sub_zero (log _),← hz]
  exact d.hb _

include L in
theorem block_rec (n m : ℕ) :
    variance (logBlock n (m+1)) (θ ⊗ₘ source M) =
      variance (logBlock (n+1) m) (θ ⊗ₘ source M) +
      2*(∑ k ∈ range m, autoCov M θ n k) + variance (logAt n) (θ ⊗ₘ source M) := by
  have hh : logBlock (S:=S) n (m+1) =
      (∑ i ∈ range m, logAt (n+i+1)) + logAt n := by
    rw [logBlock,sum_range_succ']
    simp only [← Nat.add_assoc,add_zero]
  have hs (i : ℕ) (_ : i ∈ range m) := log_lp θ L (n+i+1)
  rw [hh,variance_add (memLp_finsetSum' _ hs) (log_lp θ L n),covariance_sum_left' hs (log_lp θ L n)]
  have he (i : ℕ) : n+i+1 = n+1+i := by omega
  have ht (i : ℕ) : covariance (logAt (n+i+1)) (logAt n) (θ ⊗ₘ source M) =
      autoCov M θ n i := covariance_comm _ _
  simp_rw [ht,he]
  rfl

theorem geometric_error {f : ℕ → ℝ} {C r : ℝ} (hr : 0 ≤ r) (hl : r < 1)
    (hs : Summable f) (hb : ∀ i, |f i| ≤ C*r^i) (m : ℕ) :
    |(∑ i ∈ range m, f i) - ∑' i, f i| ≤ C * (1-r)⁻¹ * r^m := by
  rw [← hs.sum_add_tsum_nat_add m,sub_add_cancel_left,abs_neg,← Real.norm_eq_abs]
  have ht := (summable_nat_add_iff m).mpr hs
  refine (norm_tsum_le_tsum_norm ht.norm).trans ?_
  have hg := ((summable_geometric_of_lt_one hr hl).mul_left C).mul_right (r^m)
  refine (ht.norm.tsum_le_tsum (g:=fun i => C*r^i*r^m) (fun i => ?_) hg).trans_eq ?_
  · rw [Real.norm_eq_abs,mul_assoc,← pow_add]
    exact hb _
  · rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one hr hl]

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
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {T : Mixing S} (p : Equilibrium T)


variable {M} (hp : transition T.P θ id id) (h0 : starts θ p)
    (L : ∀ i, BandLaw (M i))

def offset (a : ℕ → ℝ) (m : ℕ) := 2*((∑ i ∈ range m, a i) - ∑' i, a i)

include hp h0 L in
theorem exact_block (n m : ℕ) :
    variance (logBlock n m) (θ ⊗ₘ source M) - m * asymVar M θ 0 =
      ∑ i ∈ range m, offset (autoCov M θ 0) i := by
  obtain ⟨d⟩ := center_exists M L (drift M p)
  have hc (j : ℕ) : autoCov M θ j = autoCov M θ 0 := by
    funext k
    rw [log_cov θ p hp h0 L d,log_cov θ p hp h0 L d]
  have hv (j : ℕ) : variance (logAt j) (θ ⊗ₘ source M) = variance (logAt 0) (θ ⊗ₘ source M) := by
    rw [log_var θ p hp h0 L d,log_var θ p hp h0 L d]
  induction m generalizing n with
  | zero => simp [logBlock]
  | succ m ih =>
    rw [block_rec θ L,hc n,hv n,sum_range_succ,← ih (n+1),Nat.cast_succ]
    unfold asymVar offset
    ring

theorem offset_decay {a : ℕ → ℝ} {C r : ℝ} (hr : 0 ≤ r) (hl : r < 1)
    (hs : Summable a) (hb : ∀ i, |a i| ≤ C*r^i) (m : ℕ) :
    |offset a m| ≤ 2 * C * (1-r)⁻¹ * r^m := by
  rw [offset,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [geometric_error hr hl hs hb m]

include hp h0 L in
theorem variance_expansion :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n m : ℕ,
      |variance (logBlock n m) (θ ⊗ₘ source M) - m * asymVar M θ 0 -
        ∑' i, offset (autoCov M θ 0) i| ≤ D*T.rate^m := by
  obtain ⟨C,hC,hs⟩ := positive_variance θ p hp h0 L
  obtain ⟨_,hb,ht,_⟩ := hs 0
  have hf := offset_decay T.rate_nn T.rate_lt ht hb
  have hg := (summable_geometric_of_lt_one T.rate_nn T.rate_lt).mul_left (2*C*(1-T.rate)⁻¹)
  have ha : Summable (offset (autoCov M θ 0)) :=
    hg.of_norm_bounded fun i => by rw [Real.norm_eq_abs];exact hf i
  refine ⟨2*C*(1-T.rate)⁻¹*(1-T.rate)⁻¹,?_,fun n m => ?_⟩
  · have hh := sub_pos.mpr T.rate_lt
    positivity
  rw [exact_block θ p hp h0 L]
  exact geometric_error T.rate_nn T.rate_lt ha hf m

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

def proxy (b : ℝ) : ℝ≥0 := ((‖b - -b‖₊ / 2) ^ 2)

theorem proxy_coe (b : ℝ) : (proxy b : ℝ) = b^2 := by
  simp only [proxy,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,coe_nnnorm,Real.norm_eq_abs,
    div_pow,sq_abs]
  ring

theorem bounded_step {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X : Ω → ℝ}
    (hx : Measurable[mΩ] X) {b : ℝ} (hb : ∀ z, |X z| ≤ b)
    (hz : ∀ E, MeasurableSet[m] E → ∫ z in E, X z ∂μ = 0) :
    HasCondSubgaussianMGF m hm X (proxy b) μ := by
  let : MeasurableSpace Ω := mΩ
  have h (z : Ω) : X z ∈ Set.Icc (-b) b := abs_le.mp (hb z)
  have hi : Integrable X μ := Integrable.of_mem_Icc _ _ hx.aemeasurable (ae_of_all _ h)
  have he : (fun _ => (0:ℝ)) =ᵐ[μ] μ[X | m] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hi (fun _ _ _ => (integrable_const _).integrableOn)
      (fun E hE _ => by rw [hz E hE];simp) stronglyMeasurable_const.aestronglyMeasurable
  have ht := StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm
    stronglyMeasurable_const stronglyMeasurable_condExp he
  constructor
  · intro t
    rw [condExpKernel_comp_trim hm]
    exact integrable_exp_mul_of_mem_Icc hx.aemeasurable (ae_of_all _ h)
  filter_upwards [ht.trans (condExp_ae_eq_trim_integral_condExpKernel hm hi)] with z hz'
  exact (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hx.aemeasurable
    (ae_of_all _ h) hz'.symm).mgf_le

theorem window_mgf (H : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (ha : ∀ i, Measurable[H (i+1)] (X i)) {b : ℕ → ℝ} (hb : ∀ i z, |X i z| ≤ b i)
    (hz : ∀ i E, MeasurableSet[H i] E → ∫ z in E, X i z ∂μ = 0) (n m : ℕ) :
    HasSubgaussianMGF (fun z => ∑ i ∈ range m, X (n+i) z)
      (∑ i ∈ range m, proxy (b (n+i))) μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : Measurable[H (n+m)] (fun z => ∑ i ∈ range m, X (n+i) z) := by
      refine Finset.measurable_fun_sum _ fun i hi => ?_
      exact (ha _).mono (H.mono (by have := mem_range.mp hi;omega)) le_rfl
    have hx := bounded_step (μ:=μ) (H.le (n+m)) ((ha _).mono (H.le _) le_rfl)
      (hb (n+m)) (hz (n+m))
    simp only [sum_range_succ]
    exact HasSubgaussianMGF.add_of_hasCondSubgaussianMGF (H.le (n+m))
      (HasSubgaussianMGF.trim _ h ih) hx

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem window_tail (H : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (ha : ∀ i, Measurable[H (i+1)] (X i)) {B : ℝ} (hb : ∀ i z, |X i z| ≤ B)
    (hz : ∀ i E, MeasurableSet[H i] E → ∫ z in E, X i z ∂μ = 0) (n m : ℕ)
    {x : ℝ} (hx : 0 < x) :
    μ.real {z | x < |∑ i ∈ range m, X (n+i) z|} ≤ 2 * exp (-x^2/(2*m*B^2)) := by
  have hg := window_mgf H X ha (b:=fun _ => B) hb hz n m
  let F := fun z => ∑ i ∈ range m, X (n+i) z
  have hu : {z | x < |F z|} ⊆ {z | x ≤ F z} ∪ {z | x ≤ (-F) z} := by
    intro z hw
    change x < |F z| at hw
    rcases lt_abs.mp hw with a|a
    · exact Or.inl a.le
    exact Or.inr (show x ≤ -(F z) by linarith)
  refine (measureReal_mono hu).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hg.measure_ge_le hx.le) (hg.neg.measure_ge_le hx.le)).trans ?_))
  rw [← two_mul,sum_const,card_range,nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast,proxy_coe,
    mul_assoc 2 (m:ℝ)]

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
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {T : Mixing S} (p : Equilibrium T)


def jump (G : ℝ → ℝ) (u : S → ℝ) (n : ℕ) (z : Scene S) :=
  G (z.2 (n+1)) + u (z.1 (n+1)) - u (z.1 n)

variable {G : ℝ → ℝ} {u : S → ℝ} {B A : ℝ}

theorem jump_meas (hg : Measurable G) (u : S → ℝ) (n : ℕ) :
    Measurable[history S (n+1)] (jump G u n) := by
  let : MeasurableSpace (Scene S) := history S (n+1)
  exact ((hg.comp (current_m _)).add ((measurable_of_countable u).comp (state_m _))).sub
    ((measurable_of_countable u).comp ((state_m n).mono
      ((history S).mono (Nat.le_succ n)) le_rfl))

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] in
theorem jump_bound (hb : ∀ x, |G x| ≤ B) (hu : ∀ i, |u i| ≤ A) (n : ℕ) (z : Scene S) :
    |jump G u n z| ≤ B + 2*A := by
  refine (abs_sub _ _).trans ?_
  linarith [abs_add_le (G (z.2 (n+1))) (u (z.1 (n+1))),hb (z.2 (n+1)),hu (z.1 (n+1)),hu (z.1 n)]

theorem jump_zero (hp : transition T.P θ id id) (hg : Measurable G) (hb : ∀ x, |G x| ≤ B)
    (hu : ∀ i, T.act (fun j => profile M G j + u j) i = u i)
    (n : ℕ) (E : Set (Scene S)) (he : MeasurableSet[history S n] E) :
    ∫ z in E, jump G u n z ∂θ ⊗ₘ source M = 0 := by
  have hi : IntegrableOn (fun z : Scene S => G (z.2 (n+1))) E (θ ⊗ₘ source M) :=
    (bounded_int _ (hg.comp ((measurable_pi_apply _).comp measurable_snd))
      (fun _ => hb _)).integrableOn
  have hu' := (state_int M θ (n+1) u).integrableOn (s:=E)
  have hf := (state_int M θ (n+1) (profile M G)).integrableOn (s:=E)
  have hi' : IntegrableOn (fun z : Scene S => G (z.2 (n+1)) + u (z.1 (n+1))) E
      (θ ⊗ₘ source M) := hi.add hu'
  unfold jump
  rw [integral_sub hi' (state_int M θ n u).integrableOn,integral_add hi hu',
    emission_predict M θ he hg hb]
  change (∫ z in E, profile M G (z.1 (n+1)) ∂θ ⊗ₘ source M) + _ - _ = 0
  rw [← integral_add hf hu',state_predict M θ T hp n (fun j => profile M G j + u j) he]
  simp_rw [hu,sub_self]

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] in
theorem telescope (G : ℝ → ℝ) (u : S → ℝ) (n m : ℕ) (z : Scene S) :
    (∑ i ∈ range m, jump G u (n+i) z) =
      (∑ i ∈ range m, G (z.2 (n+i+1))) + u (z.1 (n+m)) - u (z.1 n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,ih,jump,← Nat.add_assoc]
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
open scoped Topology

variable {S : Type*} [MeasurableSpace S]
variable [MeasurableSingletonClass S] [Fintype S]
    (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]

variable {T : Mixing S} (p : Equilibrium T)


variable {M} {χ : ℝ} (e : Centered M χ)

omit [IsProbabilityMeasure θ] in
theorem window_error (u : S → ℝ) {A : ℝ} (hu : ∀ i, |u i| ≤ A) (n m : ℕ) :
    ∀ᵐ z ∂θ ⊗ₘ source M, |logBlock n m z - m*χ| ≤
      |∑ i ∈ range m, jump e.G u (n+i) z| + (2*e.B+2*A) := by
  filter_upwards [ae_all_iff.mpr (e.path θ)] with z hz
  let F := fun i => e.G (z.2 (n+i))
  have hl : logBlock n m z - m*χ = ∑ i ∈ range m, F i := by
    unfold logBlock
    rw [Finset.sum_apply]
    have h (i : ℕ) : F i = logAt (n+i) z - χ := hz _
    simp_rw [h,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have hs := (sum_range_succ F m).symm.trans (sum_range_succ' F m)
  have hh : (∑ i ∈ range m, F (i+1)) = ∑ i ∈ range m, e.G (z.2 (n+i+1)) := by
    simp only [F,← Nat.add_assoc]
  rw [hh] at hs
  rw [hl,telescope]
  have h1 : |F 0| ≤ e.B := e.hb _
  have h2 : |F m| ≤ e.B := e.hb _
  have h3 := hu (z.1 n)
  have h4 := hu (z.1 (n+m))
  apply abs_le.mpr
  obtain ⟨a,b⟩ := abs_le.mp h1
  obtain ⟨c,d⟩ := abs_le.mp h2
  obtain ⟨g,h⟩ := abs_le.mp h3
  obtain ⟨j,k⟩ := abs_le.mp h4
  generalize hx : (∑ i ∈ range m, e.G (z.2 (n+i+1))) + u (z.1 (n+m)) - u (z.1 n) = w
  constructor <;> linarith [neg_abs_le w,le_abs_self w]

variable (M)

omit [MeasurableSpace S] [MeasurableSingletonClass S] [∀ i, IsProbabilityMeasure (M i)] in
theorem poisson_carry {G : ℝ → ℝ} (hz : p.avg (profile M G) = 0) :
    ∃ u : S → ℝ, ∀ i, T.act (fun j => profile M G j + u j) i = u i := by
  let f := profile M G
  let v := Equilibrium.potential T f
  refine ⟨T.act v,fun i => ?_⟩
  have h : (fun j => profile M G j + T.act v j) = v := funext fun j =>
    (p.potential_step hz j).symm
  rw [h]


theorem concentration (L : ∀ i, BandLaw (M i)) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 < D ∧ ∀ θ : Measure (ℕ → S), ∀ [IsProbabilityMeasure θ],
      transition T.P θ id id → ∀ n m : ℕ, ∀ x : ℝ, 0 < x →
      (θ ⊗ₘ source M).real {z | x+C < |logBlock n m z - m*drift M p|} ≤
        2 * exp (-x^2/(2*m*D^2)) := by
  obtain ⟨d⟩ := center_exists M L (drift M p)
  obtain ⟨u,hu⟩ := poisson_carry M p (d.zero p L)
  obtain ⟨A,hA⟩ := (Set.finite_range fun i => |u i|).bddAbove
  have ha (i : S) : |u i| ≤ A := hA (Set.mem_range_self i)
  have ha0 := (abs_nonneg _).trans (ha T.o)
  have hb0 := (abs_nonneg _).trans (d.hb 0)
  refine ⟨2*d.B+2*A,d.B+2*A+1,by positivity,by positivity,?_⟩
  intro ν hν hp n m x hx
  have ht := window_tail (history S) (jump d.G u) (jump_meas d.hm u)
    (B:=d.B+2*A+1) (fun i z => (jump_bound d.hb ha i z).trans (by linarith))
    (jump_zero M ν hp d.hm d.hb hu) n m hx
  refine le_trans ?_ ht
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [window_error ν d u ha n m] with z hz
  exact fun h => lt_of_add_lt_add_right (lt_of_lt_of_le h hz)

end Irregular.Posterior
end
end
#print axioms Irregular.Posterior.Equilibrium.avg_const
#print axioms Irregular.Posterior.Equilibrium.avg_act
#print axioms Irregular.Posterior.Equilibrium.avg_bound
#print axioms Irregular.Posterior.Equilibrium.avg_walk
#print axioms Irregular.Posterior.Equilibrium.decay
#print axioms Irregular.Posterior.Equilibrium.walk_sum
#print axioms Irregular.Posterior.Equilibrium.lag_sum
#print axioms Irregular.Posterior.Equilibrium.lag_decay
#print axioms Irregular.Posterior.Equilibrium.potential_step
#print axioms Irregular.Posterior.Equilibrium.sum_lag
#print axioms Irregular.Posterior.Equilibrium.energy_formula
#print axioms Irregular.Posterior.Equilibrium.row_energy
#print axioms Irregular.Posterior.Equilibrium.state_variance_nn
#print axioms Irregular.Posterior.Equilibrium.var_positive
#print axioms Irregular.Posterior.marginal
#print axioms Irregular.Posterior.equilibrium_mean
#print axioms Irregular.Posterior.weighted_step
#print axioms Irregular.Posterior.shift_walk
#print axioms Irregular.Posterior.state_forward
#print axioms Irregular.Posterior.emit_forward
#print axioms Irregular.Posterior.future_product
#print axioms Irregular.Posterior.profile_mul
#print axioms Irregular.Posterior.profile_mean
#print axioms Irregular.Posterior.emitted_lag
#print axioms Irregular.Posterior.emitted_sq
#print axioms Irregular.Posterior.center_exists
#print axioms Irregular.Posterior.Centered.path
#print axioms Irregular.Posterior.Centered.pos
#print axioms Irregular.Posterior.Centered.zero
#print axioms Irregular.Posterior.Centered.int
#print axioms Irregular.Posterior.mean_logAt
#print axioms Irregular.Posterior.log_cov
#print axioms Irregular.Posterior.log_var
#print axioms Irregular.Posterior.positive_variance
#print axioms Irregular.Posterior.log_lp
#print axioms Irregular.Posterior.block_rec
#print axioms Irregular.Posterior.geometric_error
#print axioms Irregular.Posterior.exact_block
#print axioms Irregular.Posterior.offset_decay
#print axioms Irregular.Posterior.variance_expansion
#print axioms Irregular.Posterior.proxy_coe
#print axioms Irregular.Posterior.bounded_step
#print axioms Irregular.Posterior.window_mgf
#print axioms Irregular.Posterior.window_tail
#print axioms Irregular.Posterior.jump_meas
#print axioms Irregular.Posterior.jump_bound
#print axioms Irregular.Posterior.jump_zero
#print axioms Irregular.Posterior.telescope
#print axioms Irregular.Posterior.window_error
#print axioms Irregular.Posterior.poisson_carry
#print axioms Irregular.Posterior.concentration
