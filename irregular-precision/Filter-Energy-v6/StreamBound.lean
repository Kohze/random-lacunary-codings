import StreamIdentity
open MeasureTheory Real Finset
noncomputable section
namespace Irregular
variable {A κ : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

theorem stream_bound (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] {t k : ℕ} (hkt : t+1 < k)
    (S : Finset A) (hs : ∀ᵐ y ∂q (t+1), y ∈ S)
    (T : Finset κ) (D : κ → Set ℝ) (g : ℝ → κ)
    (hg : ∀ᵐ y ∂p k, g y ∈ T) (ht : ∀ i ∈ T, MeasurableSet {x | g x = i})
    (a b : ℝ) (ρ ψ : ℝ → ℝ)
    (hd : ∀ i ∈ T, (p k).real {x | g x = i} = ∫ y in D i, ψ y)
    (hr : Measurable ρ) (hrn : ∀ x, 0 ≤ ρ x)
    (hrp : p (t+1) = (volume.restrict (Set.Ioc a b)).withDensity (fun x => ENNReal.ofReal (ρ x)))
    (W : A → ℝ → ℝ)
    {G R : ℝ} (U : A → ℝ)
    (hc : ∀ y ∈ S, FreshBound a b ρ ψ T D (fun v => ((W y v - 1:ℝ):ℂ)) R G (U y))
    {s : ℕ} (hst : s ≤ t) (V : (ℕ → ℝ) → ℕ → ℝ) (B : (ℕ → ℝ) → ℝ) (r : ℝ)
    (hv : ∀ j, Measurable fun ω => V ω j) (hB : Measurable B)
    (L : (ℕ → ℝ) → ℝ → ℕ → A → ℝ)
    (hl : ∀ j, Measurable fun z : ((ℕ → ℝ) × ℝ) × A => L z.1.1 z.1.2 j z.2)
    (hn : ∀ ω u, ∀ j ∈ Icc s t, ∀ y, 0 ≤ L ω u j y)
    (hi : ∀ ω u, ∀ j ∈ Icc s t, Integrable (L ω u j) (q j))
    (hm : ∀ ω u, ∀ j ∈ Icc s t, (∫ y, L ω u j y ∂q j) ≤ 1)
    {f : (ℕ → ℝ) → ℝ → ℝ} (hf : ∀ ω u, 0 ≤ f ω u) (hfm : Measurable (Function.uncurry f))
    (hf₂ : Integrable (fun z : (ℕ → ℝ) × ℝ => f z.1 z.2 ^ 2) ((Measure.infinitePi p).prod volume))
    (hz : ∀ ω u, u ∉ Set.Icc (-R) R → f ω u = 0)
    (hpast : UsesThrough t f) (hscale : ∀ j ∈ Icc s t, UsesThrough t (fun x => V x j))
    (hbudget : UsesThrough t B)
    (hlaw : ∀ j ∈ Icc s t, UsesThrough t (fun x u => L x u j)) :
    let F := fun (ω : ℕ → ℝ) (x : ℕ → A) (u : ℝ) =>
      cutDensity (f ω) (L ω) s t (prefixCap (V ω) G (B ω) r) (u,x)
    let ν := ((Measure.infinitePi p).prod (volume : Measure ℝ)).prod (Measure.infinitePi q)
    let Z := streamDelta ψ D g W t k (fun x => V x t) F
    Integrable (fun w => Z w ^ 2) ν →
    (∫ w, Z w ^ 2 ∂ν) ≤
      (∑ y ∈ S, (q (t+1)).real {y} * U y) * exp r *
      ∫ ω, ∫ u, f ω u ^ 2 ∂volume ∂Measure.infinitePi p := by
  intro F ν Z hZ
  let P := Measure.infinitePi p
  let Q := Measure.infinitePi q
  let w := fun y => (q (t+1)).real {y}
  have hw (y) (_ : y ∈ S) : 0 ≤ w y := measureReal_nonneg
  have hb (i : ℕ) (hi : i ∈ Icc s t) :
      UsesThrough t (fun ω => prefixCap (V ω) G (B ω) r i) := by
    intro x x' h
    have he : V x i = V x' i := hscale i hi x x' h
    simp only [prefixCap,he,hbudget x x' h]
  have hF : ∀ x x' y y', (∀ i, i ≤ t → x i = x' i) → (∀ i, i ≤ t → y i = y' i) →
      F x y = F x' y' := fun x x' y y' h₁ h₂ => funext fun u =>
    cut_past f L (fun ω => prefixCap (V ω) G (B ω) r) hpast hlaw hb x x' y y' h₁ h₂ u
  have he := stream_identity p q hkt S hs T D g hg ht a b ρ ψ hd hr hrn hrp W
    (fun ω => V ω t) (hscale t (mem_Icc.mpr ⟨hst,le_rfl⟩)) F hF hZ
  refine he.trans_le ?_
  let H := fun c (z : (ℕ → ℝ) × (ℕ → A)) =>
    freshSquare a b ρ ψ T D (W c) (F z.1 z.2) (V z.1 t)
  have hI (c : A) (h : c ∈ S) : Integrable (H c) (P.prod Q) := by
    simp only [H,fresh_square_eq]
    exact (class_history (hc c h) P q hst V B r hv hB L hl hn hi hm hf hfm hf₂ hz).1
  have hwI (c : A) (h : c ∈ S) := (hI c h).const_mul (w c)
  let J := fun z => ∑ c ∈ S, w c * H c z
  have hJ : Integrable J (P.prod Q) := integrable_finsetSum S hwI
  refine (integral_prod J hJ).symm.trans_le ?_
  unfold J
  rw [integral_finsetSum _ hwI]
  refine le_trans (le_of_eq ?_) (fresh_letter_average S w hw W U hc P q hst V B r
    hv hB L hl hn hi hm hf hfm hf₂ hz)
  apply sum_congr rfl
  intro c h
  rw [integral_const_mul,integral_prod _ (hI c h)]

end Irregular
