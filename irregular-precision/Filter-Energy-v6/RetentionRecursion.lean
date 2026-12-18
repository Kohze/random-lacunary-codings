import RetentionStep
import UniformChain
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

variable {C : ℝ}

theorem index_unique {i j t : ℕ} (hi : t ∈ Icc (d.s i) (d.n i))
    (hj : t ∈ Icc (d.s j) (d.n j)) : i = j := by
  have hs : StrictMono d.s := strictMono_nat_of_lt_succ fun k => by
    rw [d.start]; exact Nat.lt_succ_of_le (d.block k).hsn
  obtain ⟨hi',hi''⟩ := mem_Icc.mp hi
  obtain ⟨hj',hj''⟩ := mem_Icc.mp hj
  rcases lt_trichotomy i j with h|h|h
  · have he := hs.monotone (show i+1 ≤ j from h)
    rw [d.start] at he
    omega
  · exact h
  have he := hs.monotone (show j+1 ≤ i from h)
  rw [d.start] at he
  omega

theorem index_next (b : Budget d ι C) (t : ℕ) (ht : d.s 0 ≤ t) :
    b.i (t+1) = d.successor (b.i t) t := by
  refine d.index_unique (b.ht (t+1) (by omega)) ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (b.ht t ht)
  unfold successor
  split
  · exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [d.start]
  exact mem_Icc.mpr ⟨by omega,by have := (d.block (b.i t+1)).hsn; rw [d.start] at this; omega⟩

def opening (w : Scales × Letters A) :=
  (∫ z, d.initial.f w.1 w.2 z * (d.block 0).L w.1 z (d.s 0) (w.2 (d.s 0))) - 1

def H (b : Budget d ι C) : ℕ → Scales × Letters A → ℝ
  | 0 => fun _ => 1
  | j+1 => d.retained (b.i (d.s 0+j)) (d.s 0+j)

def Z (b : Budget d ι C) : ℕ → Scales × Letters A → ℝ
  | 0 => d.opening
  | j+1 => d.massDelta (b.i (d.s 0+j)) (d.s 0+j)

theorem retained_recursion (b : Budget d ι C) (w : Scales × Letters A) :
    d.H b 0 w = 1 ∧ ∀ j, 0 ≤ d.H b j w ∧ d.H b (j+1) w ≤ d.H b j w + d.Z b j w := by
  refine ⟨rfl,?_⟩
  intro j
  cases j with
  | zero =>
    have ht := mem_Icc.mpr (And.intro le_rfl (d.block 0).hsn)
    have he := d.index_unique (b.ht (d.s 0) le_rfl) ht
    have hi : d.incomingTotal b.S 0 w.1 w.2 = d.initial.f w.1 w.2 := by
      funext z
      simp only [incomingTotal,profile,sum_const,classWords_zero,one_smul]
    refine ⟨zero_le_one,?_⟩
    simp only [H,Z,opening,Nat.add_zero,he,retained,add_sub_cancel,← hi]
    exact integral_mono (d.raw_int b.hc _ ht w.1 w.2)
      (d.letter_int _ ht w.1 w.2 (d.incoming_int b.S 0 w.1 w.2)) (d.raw_first b.hc 0 w.1 w.2)
  | succ j =>
    have ht := Nat.le_add_right (d.s 0) j
    simp only [H,Z,← Nat.add_assoc,d.index_next b _ ht]
    exact d.retention_step b.hc _ (b.ht _ ht) w

end FilterChain
end Irregular
