import StreamBlock

open MeasureTheory Finset Real
noncomputable section
namespace Irregular

/-- Joint measurability in the scale history, letter record and latent
    coordinate, with the class index fixed before the block. -/
theorem terminal_measurable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {s n : ℕ} (hsn : s ≤ n) (r : ℤ) {L : Ω → ℝ → ℕ → A → ℝ}
    {V : Ω → ℕ → ℝ} (G : ℝ)
    (hl : ∀ j, Measurable fun z : (Ω × ℝ) × A => L z.1.1 z.1.2 j z.2)
    (hv : ∀ j, Measurable fun ω => V ω j) :
    MeasurableSet {z : (Ω × (ℕ → A)) × ℝ |
      (z.2,z.1.2) ∈ finalClass (L z.1.1) hsn (V z.1.1) G r} := by
  let F := fun j (z : (Ω × (ℕ → A)) × ℝ) =>
    (∑ i ∈ Icc s j, log (L z.1.1 z.2 i (z.1.2 i))) - max (V z.1.1 j-G) 0
  have hm (i : ℕ) : Measurable fun z : (Ω × (ℕ → A)) × ℝ =>
      log (L z.1.1 z.2 i (z.1.2 i)) := by
    exact Real.measurable_log.comp ((hl i).comp
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))))
  have hF (j : ℕ) : Measurable (F j) :=
    (Finset.measurable_fun_sum (Icc s j) (fun i _ => hm i)).sub
      ((((hv j).comp (measurable_fst.comp measurable_fst)).sub measurable_const).max
        measurable_const)
  have hmax : Measurable fun z => (Icc s n).sup' (nonempty_Icc.mpr hsn) (fun j => F j z) := by
    simpa only [← Finset.sup'_apply] using
      (Finset.measurable_sup' (nonempty_Icc.mpr hsn) (fun j _ => hF j))
  have hc : Measurable (fun x : ℝ => ⌈x⌉) := Int.ceil_mono.measurable
  exact measurableSet_eq_fun (hc.comp hmax) (measurable_const (a:=r))

/-- The terminal selection and class output use only the likelihoods
    actually sampled in this block and the visible scale on that block. -/
theorem terminal_congr {A : Type*} {s n : ℕ} (hsn : s ≤ n) (r : ℤ) (G : ℝ)
    {L L' : ℝ → ℕ → A → ℝ} {V V' : ℕ → ℝ} {x x' : ℕ → A}
    (hl : ∀ i ∈ Icc s n, ∀ u, L u i (x i) = L' u i (x' i))
    (hv : ∀ i ∈ Icc s n, V i = V' i)
    (f : ℝ → ℝ) (B : ℝ) (u : ℝ) :
    ((u,x) ∈ finalClass L hsn V G r ↔ (u,x') ∈ finalClass L' hsn V' G r) ∧
      classOutput f L s n V B (finalClass L hsn V G r) x u =
        classOutput f L' s n V' B (finalClass L' hsn V' G r) x' u := by
  have hsub (j : ℕ) (hj : j ∈ Icc s n) : Icc s j ⊆ Icc s n :=
    Icc_subset_Icc le_rfl (mem_Icc.mp hj).2
  have hclass : (u,x) ∈ finalClass L hsn V G r ↔ (u,x') ∈ finalClass L' hsn V' G r := by
    let W := fun j => (∑ i ∈ Icc s j, log (L u i (x i))) - max (V j-G) 0
    let W' := fun j => (∑ i ∈ Icc s j, log (L' u i (x' i))) - max (V' j-G) 0
    have hw : (Icc s n).sup' (nonempty_Icc.mpr hsn) W =
        (Icc s n).sup' (nonempty_Icc.mpr hsn) W' := by
      apply sup'_congr _ rfl
      intro j hj
      unfold W W'
      rw [hv j hj]
      exact congrArg (· - max (V' j-G) 0)
        (sum_congr rfl fun i hi => congrArg log (hl i (hsub j hj hi) u))
    simp only [finalClass,Set.mem_ofPred_eq]
    exact iff_of_eq (congrArg (fun a : ℝ => ⌈a⌉ = r) hw)
  refine ⟨hclass,?_⟩
  have ht (j : ℕ) (hj : j ∈ Icc s n) : through L s j (u,x) = through L' s j (u,x') :=
    prod_congr rfl fun i hi => hl i (hsub j hj hi) u
  have hs : (u,x) ∈ survived L s n (budgetCap V B) ↔
      (u,x') ∈ survived L' s n (budgetCap V' B) := by
    unfold survived
    simp only [Set.mem_ofPred_eq]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [ht j hj,budgetCap,budgetCap,hv j hj]
  unfold classOutput
  by_cases hc : (u,x) ∈ finalClass L hsn V G r
  · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (hclass.mp hc)]
    unfold cutDensity
    by_cases hd : (u,x) ∈ survived L s n (budgetCap V B)
    · rw [Set.indicator_of_mem hd,Set.indicator_of_mem (hs.mp hd),
        ht n (mem_Icc.mpr ⟨hsn,le_rfl⟩)]
    rw [Set.indicator_of_notMem hd,Set.indicator_of_notMem (mt hs.mpr hd)]
  rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (mt hclass.mpr hc)]

end Irregular
