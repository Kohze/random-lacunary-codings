import StreamBound
import ProductBlock

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
variable {A κ : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    {s n : ℕ} {hsn : s ≤ n} {r : ℤ}

/-- An adapted masked block in two independent product streams. The
    kernel uses only the successor bin. Each interior likelihood is
    evaluated at the current multiplier and the preceding visible scale.
    No assumption bounds the innovation moments in the joint experiment. -/
theorem stream_block (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]
    (P : (ℕ → ℝ) → ClassPath A hsn r) {D₀ G R M : ℝ}
    (hd₀ : ∀ x, (P x).D ≤ D₀) (hG : ∀ x, (P x).G = G)
    (hk : ∀ x, Integrable (P x).K) (hk₁ : ∀ x, (∫ u, (P x).K u) ≤ 1)
    (ha : Measurable fun v : (ℕ → ℝ) × ℝ => spread (P v.1).K (P v.1).f v.2)
    (S : Finset A) (hs : ∀ t ∈ Ico s n, ∀ᵐ y ∂q (t+1), y ∈ S)
    (T : Finset κ) (D : κ → Set ℝ) (g : ℝ → κ)
    (hg : ∀ᵐ y ∂p (n+1), g y ∈ T) (ht : ∀ i ∈ T, MeasurableSet {x | g x = i})
    (a b : ℝ) (ρ : ℕ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (hd : ∀ i ∈ T, (p (n+1)).real {x | g x = i} = ∫ y in D i, ψ y)
    (hK : ∀ x, (P x).K = logBin ψ D (g (x (n+1))))
    (hr : ∀ t ∈ Ico s n, Measurable (ρ t)) (hrn : ∀ t ∈ Ico s n, ∀ x, 0 ≤ ρ t x)
    (hrp : ∀ t ∈ Ico s n, p (t+1) =
      (volume.restrict (Set.Ioc a b)).withDensity (fun x => ENNReal.ofReal (ρ t x)))
    (W : ℕ → A → ℝ → ℝ) (U : ℕ → A → ℝ)
    (hw : ∀ x, ∀ t ∈ Ico s n, ∀ u y,
      (P x).L u (t+1) y = W t y (exp ((P x).V t + u) * x (t+1)))
    (hc : ∀ t ∈ Ico s n, ∀ y ∈ S,
      FreshBound a b (ρ t) ψ T D (fun v => ((W t y v - 1:ℝ):ℂ)) R G (U t y))
    (hM : ∀ t ∈ Ico s n, (∑ y ∈ S, (q (t+1)).real {y} * U t y) ≤ M)
    (hv : ∀ j, Measurable fun ω => (P ω).V j) (hB : Measurable fun ω => (P ω).B)
    (hl : ∀ j, Measurable fun z : ((ℕ → ℝ) × ℝ) × A => (P z.1.1).L z.1.2 j z.2)
    (hi : ∀ ω u, ∀ j ∈ Icc s n, Integrable ((P ω).L u j) (q j))
    (hm : ∀ ω u, ∀ j ∈ Icc s n, (∫ y, (P ω).L u j y ∂q j) ≤ 1)
    (hfm : Measurable fun z : (ℕ → ℝ) × ℝ => (P z.1).f z.2)
    (hf₂ : Integrable (fun z : (ℕ → ℝ) × ℝ => (P z.1).f z.2 ^ 2)
      ((Measure.infinitePi p).prod volume))
    (hz : ∀ ω u, u ∉ Set.Icc (-R) R → (P ω).f u = 0)
    (hpast : UsesThrough s (fun x => (P x).f))
    (hscale : ∀ j ∈ Icc s n, UsesThrough j (fun x => (P x).V j))
    (hbudget : UsesThrough s (fun x => (P x).B))
    (hlaw : ∀ j ∈ Icc s n, UsesThrough j (fun x u => (P x).L u j)) :
    let ν := ((Measure.infinitePi p).prod (volume : Measure ℝ)).prod (Measure.infinitePi q)
    let path := fun z : ((ℕ → ℝ) × ℝ) × (ℕ → A) => ({P z.1.1 with z := z.1.2}).readWord z.2
    let Z := fun j z => (path z).delta j
    let Y := fun z => (path z).output
    let E := ∫ x, ∫ u, (P x).f u ^ 2 ∂volume ∂Measure.infinitePi p
    (∀ j, Measurable fun z => (path z).level j) → (∀ j, Measurable (Z j)) → Measurable Y →
    Integrable (fun z => Y z ^ 2) ν ∧
    (∫ z, Y z ^ 2 ∂ν) ≤ (D₀^2 + ((n-s:ℕ):ℝ)*M*exp (r:ℝ))*E := by
  intro ν path Z Y E hu hZ hy
  have hmean (x) (j : ℕ) (hj : j ∈ Ico s n) (u) :
      (∫ y, (P x).L u (j+1) y ∂q (j+1)) ≤ 1 :=
    hm x u _ (mem_Icc.mpr ⟨(mem_Ico.mp hj).1.trans (Nat.le_succ j),(mem_Ico.mp hj).2⟩)
  have hh := fun J => product_block (Measure.infinitePi p) P q (J:=J) hd₀ hk hk₁ hmean
    ha hf₂.integral_prod_left hu hZ hy
  -- Obtain integrability first, using a finite sum as an auxiliary bound.
  let cost := fun j => ∫ z, Z j z ^ 2 ∂ν
  have hpos (j) : 0 ≤ cost j := integral_nonneg fun _ => sq_nonneg _
  have hI := (hh (∑ i ∈ Ico s n, cost i) (fun j hj =>
    single_le_sum (f:=cost) (fun i _ => hpos i) hj)).1
  have hJ (t : ℕ) (h : t ∈ Ico s n) : cost t ≤ M * exp (r:ℝ) * E := by
    obtain ⟨hst,htn⟩ := mem_Ico.mp h
    have hsub : Icc s t ⊆ Icc s n := Icc_subset_Icc le_rfl htn.le
    let F := fun x y u => cutDensity (P x).f (P x).L s t
      (prefixCap (P x).V G (P x).B r) (u,y)
    have he : Z t = streamDelta ψ D g (W t) t (n+1) (fun x => (P x).V t) F := by
      funext z
      change spreadChange (P z.1.1).K (fun u => cutDensity (P z.1.1).f (P z.1.1).L s t
        (prefixCap (P z.1.1).V (P z.1.1).G (P z.1.1).B r) (u,z.2))
        (fun u => (P z.1.1).L u (t+1) (z.2 (t+1))) z.1.2 = _
      simp only [streamDelta,F,hK,hG,hw _ t h]
    have hi' : Integrable (fun z => Z t z ^ 2) ν := hI t h
    unfold cost
    rw [he] at hi' ⊢
    have hb := stream_bound p q (t:=t) (k:=n+1) (by omega) S (hs t h) T D g hg ht
      a b (ρ t) ψ hd (hr t h) (hrn t h) (hrp t h) (W t) (U t) (hc t h)
      hst (fun x => (P x).V) (fun x => (P x).B) r hv hB (fun x => (P x).L) hl
      (fun x u j hj y => ((P x).hn u j (hsub hj) y).1)
      (fun x u j hj => hi x u j (hsub hj)) (fun x u j hj => hm x u j (hsub hj))
      (f:=fun x => (P x).f) (fun x => (P x).hf) hfm hf₂ hz
      (fun x x' e => hpast x x' fun i h' => e i (h'.trans hst))
      (fun j hj x x' e => hscale j (hsub hj) x x' fun i h' => e i (h'.trans (mem_Icc.mp hj).2))
      (fun x x' e => hbudget x x' fun i h' => e i (h'.trans hst))
      (fun j hj x x' e => hlaw j (hsub hj) x x' fun i h' => e i (h'.trans (mem_Icc.mp hj).2)) hi'
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM t h) (exp_pos _).le)
      (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _))
  obtain ⟨_,hy',he⟩ := hh (M * exp (r:ℝ) * E) hJ
  exact ⟨hy',he.trans_eq (by unfold E; ring)⟩

end Irregular
