import LiveRecord
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

open scoped Classical

theorem selected_value (r : ℕ → ℤ) (k : ℕ) (w : Record A) (u : ℝ) :
    d.selected r k w (d.coord k w.1 u) =
    if d.realized w u k = r k then d.gate r k (d.n k) w (d.coord k w.1 u) else 0 := by
  let E := finalClass ((d.block k).L w.1) (d.block k).hsn ((d.block k).V w.1) (d.block k).G (r k)
  unfold selected classOutput
  by_cases h : d.realized w u k = r k
  · have hx : (d.coord k w.1 u,w.2) ∈ E := h
    rw [ite_eq_left h,Set.indicator_of_mem hx]
    rfl
  have hx : (d.coord k w.1 u,w.2) ∉ E := h
  rw [ite_eq_right h,Set.indicator_of_notMem hx]

theorem safe_replace {r r' : ℕ → ℤ} {i : ℕ} (he : ∀ k < i, r k = r' k)
    (t : ℕ) (w : Record A) (z : ℝ) : d.logSafe r i t w z ↔ d.logSafe r' i t w z := by
  have hc : historyCharge r i = historyCharge r' i :=
    sum_congr rfl fun j hj => by rw [he j (mem_range.mp hj)]
  simp only [logSafe,hc]

theorem traced_live (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (w : Record A) (u : ℝ) (r : ℕ → ℤ) (he : ∀ j < i, r j = d.realized w u j) :
    d.traced r i (d.gate r i t) w u = d.liveWeight i t w u := by
  have he' (k) (hk : k ∈ range i) :
      d.selected r k w (d.coord k w.1 u) =
       if d.logSafe (d.realized w u) k (d.n k) w (d.coord k w.1 u)
       then d.blockWeight k (d.n k) w (d.coord k w.1 u) else 0 := by
    have hki := mem_range.mp hk
    have h := d.safe_replace (r:=r) (r':=d.realized w u) (i:=k)
      (fun j hj => he j (hj.trans hki)) (d.n k) w (d.coord k w.1 u)
    rw [d.selected_value,ite_eq_left (he k hki).symm,
      d.gate_eq r k (mem_Icc.mpr ⟨(d.block k).hsn,le_rfl⟩),h]
  unfold traced trail liveWeight trueWeight live
  rw [prod_congr rfl he',d.gate_eq r i ht,d.safe_replace he]
  by_cases h : ∀ k < i, d.logSafe (d.realized w u) k (d.n k) w (d.coord k w.1 u)
  · have hp : (∏ k ∈ range i, if d.logSafe (d.realized w u) k (d.n k) w (d.coord k w.1 u)
        then d.blockWeight k (d.n k) w (d.coord k w.1 u) else 0) =
        ∏ k ∈ range i, d.blockWeight k (d.n k) w (d.coord k w.1 u) :=
      prod_congr rfl fun k hk => ite_eq_left (h k (mem_range.mp hk))
    rw [hp]
    by_cases hv : d.logSafe (d.realized w u) i t w (d.coord i w.1 u)
    · rw [ite_eq_left hv,ite_eq_left (And.intro h hv)]
    rw [ite_eq_right hv,mul_zero]
    exact (ite_eq_right (not_and_of_not_right _ hv)).symm
  · simp only [h,false_and,ite_false]
    push Not at h
    obtain ⟨k,hki,hk⟩ := h
    rw [prod_eq_zero (mem_range.mpr hki) (ite_eq_right hk),zero_mul]

theorem traced_sum {S : ℕ → Finset ℤ} (hc : d.Covers S) (i : ℕ)
    {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i)) (w : Record A) (u : ℝ) :
    (∑ a ∈ classWords i S, d.traced (extendWord a) i (d.gate (extendWord a) i t) w u) =
      d.liveWeight i t w u := by
  let a : Fin i → ℤ := fun j => d.realized w u j
  have ha : a ∈ classWords i S := Fintype.mem_piFinset.mpr fun j =>
    hc j w.1 (d.coord j w.1 u) w.2 (a j) rfl
  rw [sum_eq_single_of_mem a ha]
  · exact d.traced_live i ht w u _ (fun j hj => by simp [extendWord,hj,a])
  intro b _ hb
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hb
  have he : d.realized w u k ≠ extendWord b k := by
    simpa [a,extendWord] using Ne.symm hk
  unfold traced trail
  rw [prod_eq_zero (mem_range.mpr k.isLt) (by rw [d.selected_value,ite_eq_right he]),zero_mul]

end FilterChain
end Irregular
