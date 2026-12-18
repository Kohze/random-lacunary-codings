import FilterIteration
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]


def Incoming.reindex {s t : ℕ} {R R' : ℝ} (F : Incoming A s R) (ht : t = s)
    (hR : R' = R) : Incoming A t R' where
  f := F.f
  nonneg := F.nonneg
  joint := F.joint
  square := F.square
  support := by rw [hR]; exact F.support
  past := by rw [ht]; exact F.past
  prior := by rw [ht]; exact F.prior

theorem Incoming.energy_nonneg {s : ℕ} {R : ℝ} (F : Incoming A s R) :
    0 ≤ F.energy p q := integral_nonneg fun _ => sq_nonneg _

structure FilterChain (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] (κ : Type*) where
  s : ℕ → ℕ
  n : ℕ → ℕ
  R : ℕ → ℝ
  C : ℕ → ℝ
  block : ∀ i, FilterBlock p q κ (s i) (n i) (R i) (C i)
  start : ∀ i, s (i+1) = n i + 1
  width : ∀ i, R (i+1) = R i + C i
  initial : Incoming A (s 0) (R 0)
  finite : initial.finite p q

def historyCharge (r : ℕ → ℤ) (i : ℕ) := ∑ j ∈ range i, max (r j : ℝ) 0

namespace FilterChain
variable (d : FilterChain p q κ)

def price (i : ℕ) := (d.block i).D₀ ^ 2 + ((d.n i-d.s i:ℕ):ℝ) * (d.block i).M

theorem price_nonneg (i : ℕ) : 0 ≤ d.price i :=
  add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (d.block i).hM₀)

theorem cost_bound (i : ℕ) (r : ℤ) :
    (d.block i).factor r ≤ d.price i * exp (max (r:ℝ) 0) := by
  unfold FilterBlock.factor price
  rw [add_mul]
  apply add_le_add
  · exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (le_max_right _ _))
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_max_left _ _))
    (mul_nonneg (Nat.cast_nonneg _) (d.block i).hM₀)

/-- The profile of an entire class history, before the first letter of
    block i. Each step uses the actual terminal restriction and reset. -/
def profile (r : ℕ → ℤ) : (i : ℕ) → Incoming A (d.s i) (d.R i)
  | 0 => d.initial
  | i+1 => ((d.block i).advance (profile r i) (historyCharge r i) (r i)).reindex
      (d.start i) (d.width i)

theorem profile_eq {r r' : ℕ → ℤ} (i : ℕ) (h : ∀ j < i, r j = r' j) :
    d.profile r i = d.profile r' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hu (j : ℕ) (hj : j < i) := h j (by omega)
    have hc : historyCharge r i = historyCharge r' i :=
      sum_congr rfl fun j hj => by rw [hu j (mem_range.mp hj)]
    rw [profile,profile,ih hu,hc,h i (by omega)]

variable [Countable A] [MeasurableSingletonClass A]

theorem profile_bound (r : ℕ → ℤ) (i : ℕ) :
    (d.profile r i).finite p q ∧
    (d.profile r i).energy p q ≤
      exp (historyCharge r i) * (∏ j ∈ range i, d.price j) * d.initial.energy p q := by
  induction i with
  | zero => simpa [profile,historyCharge] using d.finite
  | succ i ih =>
    obtain ⟨hf,he⟩ := (d.block i).advance_bound (d.profile r i) (historyCharge r i) (r i) ih.1
    rw [profile]
    refine ⟨hf,he.trans ?_⟩
    apply (mul_le_mul (d.cost_bound i (r i)) ih.2 (Incoming.energy_nonneg _)
      (mul_nonneg (d.price_nonneg i) (exp_pos _).le)).trans_eq
    unfold historyCharge
    rw [sum_range_succ,exp_add,prod_range_succ]
    ring

end FilterChain
end Irregular
