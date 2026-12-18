import StreamSlope

open Finset MeasureTheory
noncomputable section
namespace Irregular
variable {R : ℕ}

/-- A common subtraction on the terminal scale translates the score.
Only observation counts at calendar dates and scale values inside
the tested windows matter. -/
theorem clock_value_shift (P : Calendar) (N : ℕ → ℕ) (I a d : ℝ)
    (B S B' S' : ℕ → ℝ)
    (hB : ∀ t ∈ dates P, B (N t) = B' (N t))
    (hS : ∀ k ∈ P.test.K, ∀ t ∈ (P.test.W k).times, S t = S' t)
    (hJ : ∀ t ∈ P.test.J.times, S t = S' t - d) :
    value P.test (clockTrace P N I a B S) =
      value P.test (clockTrace P N I a B' S') + d := by
  have ho (t : ℕ) (ht : t ∈ dates P) :
      observed N I a B t = observed N I a B' t := by
    unfold observed
    rw [hB _ ht]
  unfold value score
  rw [add_assoc]
  congr 1
  · apply sum_congr rfl
    intro k hk
    have hs := ho (P.prev k) (mem_union_right _
      (mem_biUnion.mpr ⟨k,hk,mem_insert_self _ _⟩))
    unfold profit
    congr 1
    rw [← add_zero (peak (P.test.W k) (fun t =>
      net ((clockTrace P N I a B' S').F k t) ((clockTrace P N I a B' S').S t) (P.test.G k)))]
    apply peak_translate
    intro t ht
    have hu := ho t (mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_insert_of_mem ht⟩))
    simp only [clockTrace, hu, hs, hS k hk t ht, add_zero]
  · apply peak_translate
    intro t ht
    have hs := ho P.start (mem_union_left _ (mem_insert_self _ _))
    have hu := ho t (mem_union_left _ (mem_insert_of_mem ht))
    simp only [clockTrace, hu, hs, hJ t ht]
    ring

/-- The fresh component of the scale increments on (t₀-w,t₀] appears
once in every terminal prefix and in no retained earlier profit.
The sign of z is fixed by the subtraction convention for S. -/
theorem stream_split (P : Calendar) (N : ℕ → ℕ) (I a τ σ z : ℝ)
    (B S B' S' : ℕ → ℝ) (x : Fin (2*R) → ℝ) (t₀ w : ℕ)
    (hB : ∀ t, B t = B' t + streamPrefix 0 x t)
    (hS : ∀ t ≤ t₀-w, S t = S' t + τ * streamPrefix 1 x t)
    (hJ : ∀ t ≥ t₀, S t = S' t + τ * streamPrefix 1 x t - σ * z)
    (hp : ∀ k ∈ P.test.K, ∀ t ∈ (P.test.W k).times, t ≤ t₀-w)
    (ht : ∀ t ∈ P.test.J.times, t₀ ≤ t) :
    value P.test (clockTrace P N I a B S) =
      value P.test (streamTrace P N I a τ B' S' x) + σ * z :=
  clock_value_shift P N I a (σ*z) B S
    (fun t => B' t + streamPrefix 0 x t) (fun t => S' t + τ * streamPrefix 1 x t)
    (fun t _ => hB (N t)) (fun k hk t hu => hS t (hp k hk t hu))
    (fun t hu => hJ t (ht t hu))

/-- A score measurable at time R can be evaluated on the first 2R
coordinates alone. B' and S' allow arbitrary deterministic offsets. -/
theorem early_stream_value (P : Calendar) (N : ℕ → ℕ) (I a τ : ℝ)
    (B S B' S' : ℕ → ℝ) (x : Fin (2*R) → ℝ)
    (hB : ∀ t ≤ R, B t = B' t + streamPrefix 0 x t)
    (hS : ∀ t ≤ R, S t = S' t + τ * streamPrefix 1 x t)
    (hN : ∀ t ∈ dates P, N t ≤ R)
    (hd : ∀ t ∈ dates P, t ≤ R) :
    value P.test (clockTrace P N I a B S) =
      value P.test (streamTrace P N I a τ B' S' x) := by
  rw [← add_zero (value P.test (streamTrace P N I a τ B' S' x))]
  refine clock_value_shift P N I a 0 B S
    (fun t => B' t + streamPrefix 0 x t) (fun t => S' t + τ * streamPrefix 1 x t)
    (fun t ht => hB _ (hN t ht)) ?_ ?_
  · intro k hk t ht
    exact hS t (hd t (mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_insert_of_mem ht⟩)))
  · intro t ht
    rw [sub_zero]
    exact hS t (hd t (mem_union_left _ (mem_insert_of_mem ht)))

theorem measurable_stream_value (P : Calendar) (N : ℕ → ℕ) (I a τ : ℝ)
    (B' S' : ℕ → ℝ) :
    Measurable fun x : Fin (2*R) → ℝ => value P.test (streamTrace P N I a τ B' S' x) := by
  have h := measurable_stream_level (R := R) P N I a τ 0 (-1)
    (fun _ => B') (fun _ => S') id (fun _ => measurable_const) (fun _ => measurable_const)
    measurable_id
  simpa [streamLevel] using h

end Irregular
