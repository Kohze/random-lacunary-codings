import Epochs

/-! Overlapping epochs with independence within arithmetic progressions. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Lacunary

/-- A divergent series of nonnegative weights diverges on at least one
arithmetic progression of any prescribed positive modulus. -/
theorem divergent_residue {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hd : ¬ Summable w) :
    ∃ a : Fin m, ¬ Summable (fun i : ℕ => w (i * m + a.val)) := by
  let : NeZero m := ⟨hm.ne'⟩
  let e : Fin m × ℕ ≃ ℕ := (Equiv.prodComm _ _).trans (Nat.divModEquiv m).symm
  by_contra! h
  apply hd
  apply e.summable_iff.mp
  exact (summable_prod_of_nonneg (f := w ∘ e) (fun p => hw (e p))).mpr
    ⟨h, (hasSum_fintype _).summable⟩

private lemma large_tail_sums {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hd : ¬ Summable w)
    (N : ℕ) (B : ℝ) :
    ∃ s : Finset ℕ, (∀ i ∈ s, N ≤ i) ∧ B < ∑ i ∈ s, w i := by
  obtain ⟨M, hM, h⟩ := exists_lt_of_tendsto_atTop
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg hw).mp hd) N
    ((∑ i ∈ Finset.range N, w i) + B)
  refine ⟨Finset.Ico N M, fun _ hi => (Finset.mem_Ico.mp hi).1, ?_⟩
  rw [← Finset.sum_range_add_sum_Ico w hM] at h
  exact lt_of_add_lt_add_left h

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private lemma independent_complements {G : ℕ → Set Ω} (hi : iIndepSet G μ)
    (hm : ∀ i, MeasurableSet (G i)) : iIndepSet (fun i => (G i)ᶜ) μ := by
  apply (iIndepSet_iff_meas_biInter (fun i => (hm i).compl)).mpr
  intro s
  exact (iIndepSet_iff G μ).mp hi s (f := fun i => (G i)ᶜ) fun i _ =>
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (G i))).compl

variable [IsProbabilityMeasure μ]

/-- For Section 9.3 take `m = 16`. Epochs in distinct residue classes may
overlap arbitrarily. Within each epoch the usual geometric overlap bound
suffices, and the total window weight need only diverge over all epochs. -/
theorem infinitely_many_residue_epochs (n : ℕ → ℕ) (E : ℕ → ℕ → Set Ω) (b : ℕ → ℕ → ℝ)
    {m : ℕ} (hmpos : 0 < m) {A r : ℝ} (hA : 0 < A) (hr : 0 ≤ r) (hr' : r < 1)
    (hm : ∀ i j, j < n i → MeasurableSet (E i j))
    (hb : ∀ i j, j < n i → 0 ≤ b i j) (hl : ∀ i j, j < n i → b i j ≤ μ.real (E i j))
    (hp : ∀ i j k, j ≤ k → k < n i → μ.real (E i j ∩ E i k) ≤ A * b i j * r ^ (k-j))
    (hi : ∀ a : Fin m, iIndepSet (fun i => epoch n E (i * m + a.val)) μ)
    (hd : ¬ Summable (fun i => ∑ j ∈ Finset.range (n i), b i j)) :
    ∀ᵐ x ∂μ, ∃ᶠ i in atTop, ∃ j < n i, x ∈ E i j := by
  have hw (i : ℕ) : 0 ≤ ∑ j ∈ Finset.range (n i), b i j :=
    Finset.sum_nonneg fun j hj => hb i j (Finset.mem_range.mp hj)
  obtain ⟨a, ha⟩ := divergent_residue hmpos hw hd
  let p (i : ℕ) := i * m + a.val
  have hg (i : ℕ) : MeasurableSet (epoch n E (p i)) :=
    (Finset.range (n (p i))).measurableSet_biUnion fun j hj =>
      hm (p i) j (Finset.mem_range.mp hj)
  have h := infinitely_many_epochs μ (n ∘ p) (E ∘ p) (b ∘ p) hA hr hr'
    (fun i => hm (p i)) (fun i => hb (p i)) (fun i => hl (p i)) (fun i => hp (p i))
    (independent_complements μ (hi a) hg) (large_tail_sums (fun i => hw (p i)) ha)
  filter_upwards [h] with x hx
  apply frequently_atTop.mpr
  intro N
  obtain ⟨i, hiN, hij⟩ := frequently_atTop.mp hx N
  exact ⟨p i, hiN.trans ((Nat.le_mul_of_pos_right i hmpos).trans (Nat.le_add_right _ _)), hij⟩

end Lacunary
