import FilterPath
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A] {s n : ℕ} {R C : ℝ}
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterBlock
variable (d : FilterBlock p q κ s n R C) (F : Incoming A s R) (B : ℝ) (r : ℤ)


theorem result_congr {x x' : Scales} {w w' y y' : Letters A}
    (hx : ∀ i, i ≤ n+1 → x i = x' i) (hw : ∀ i, i < s → w i = w' i)
    (hy : ∀ i ∈ Icc s n, y i = y' i) :
    d.result F B r x w y = d.result F B r x' w' y' := by
  have he : F.f x w = F.f x' w' :=
    (F.past w x x' fun i hi => hx i (by have := d.hsn; omega)).trans (F.prior x' w w' hw)
  have hk : d.K x = d.K x' := by rw [d.hK,d.hK,hx (n+1) le_rfl]
  have hv (i) (hi : i ∈ Icc s n) : d.V x i = d.V x' i :=
    d.hscale i hi x x' fun j hj => hx j ((hj.trans (mem_Icc.mp hi).2).trans (Nat.le_succ _))
  have hl (i) (hi : i ∈ Icc s n) (u : ℝ) : d.L x u i (y i) = d.L x' u i (y' i) := by
    have h : d.L x u i = d.L x' u i := congrFun (d.hlaw i hi x x'
      fun j hj => hx j ((hj.trans (mem_Icc.mp hi).2).trans (Nat.le_succ _))) u
    rw [h,hy i hi]
  funext z
  change spread (d.K x) (classOutput (F.f x w) (d.L x) s n (d.V x) B
    (finalClass (d.L x) d.hsn (d.V x) d.G r) y) z =
    spread (d.K x') (classOutput (F.f x' w') (d.L x') s n (d.V x') B
    (finalClass (d.L x') d.hsn (d.V x') d.G r) y') z
  rw [he,hk]
  exact congrArg (fun f => spread (d.K x') f z)
    (funext fun u => (terminal_congr d.hsn r d.G hl hv (F.f x' w') B u).2)

theorem result_regular (x : Scales) (y : Letters A) :
    (∀ z, 0 ≤ d.result F B r x y y z) ∧
    Measurable (d.result F B r x y y) ∧
    Integrable (fun z => d.result F B r x y y z ^ 2) ∧
    (∀ z, z ∉ Set.Icc (-(R+C)) (R+C) → d.result F B r x y y z = 0) :=
  spread_transition (d.path F B r x y y 0) (d.hk x) (d.hk₁ x) (F.support x y) (d.hks x)

/-- The entire selected class provides the next incoming density. -/
def advance : Incoming A (n+1) (R+C) where
  f x y := d.result F B r x y y
  nonneg x y := (d.result_regular F B r x y).1
  joint := d.result_measurable F B r id measurable_id
  square x y := (d.result_regular F B r x y).2.2.1
  support x y := (d.result_regular F B r x y).2.2.2
  past y x x' hx := d.result_congr F B r hx (fun _ _ => rfl) (fun _ _ => rfl)
  prior x y y' hy := d.result_congr F B r (fun _ _ => rfl)
    (fun i hi => hy i (by have := d.hsn; omega)) (fun i hi => hy i (Nat.lt_succ_of_le (mem_Icc.mp hi).2))

theorem advance_splice (x : Scales) (w y : Letters A) :
    (d.advance F B r).f x (spliceWord s (w,y)) = d.result F B r x w y := by
  apply d.result_congr F B r (fun _ _ => rfl)
  · intro i hi
    simp [spliceWord,hi]
  intro i hi
  simp [spliceWord,not_lt.mpr (mem_Icc.mp hi).1]

end FilterBlock
end Irregular
