import PathFilter
open MeasureTheory Filter
noncomputable section
namespace Irregular

variable {Ω A B U : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace U]

def usesPrefix (n : ℕ) (E : Set ((B × (ℕ → A)) × U)) : Prop :=
  ∀ b u x y, (∀ i < n, x i = y i) → (((b,x),u) ∈ E ↔ ((b,y),u) ∈ E)

def retainedMarginal {X : Type*} (η : Measure U) (D : X × U → ℝ) (S : Set (X × U)) (x : X) :=
  ∫ u, S.indicator D (x,u) ∂η

/-- D n is the uncut prefix likelihood on observable data and an
    independent latent seed. S n is the event of no rejection through n.
    The innovation sees S n, not S (n+1). -/
theorem latent_filter (μ : Measure Ω) (q : Resets) (F V : Ω → ℕ → ℝ) (m : ℕ)
    (P : Measure (B × (ℕ → A))) [SFinite P]
    (η : Measure U) [IsProbabilityMeasure η]
    (W : Ω → B × (ℕ → A)) (T : Ω → U)
    (D : ℕ → ((B × (ℕ → A)) × U) → ℝ)
    (S : ℕ → Set ((B × (ℕ → A)) × U))
    (h₀ : ∀ v, D 0 v = 1) (hs₀ : S 0 = Set.univ)
    (hd : ∀ n, Integrable (D n) (P.prod η))
    (hn : ∀ n v, 0 ≤ D n v)
    (hs : ∀ n, MeasurableSet (S n)) (hprefix : ∀ n, usesPrefix n (S n))
    (hsub : ∀ n, S (n+1) ⊆ S n)
    (hlive : ∀ n, livePrefix q F V m n = (fun ω => (W ω,T ω)) ⁻¹' S n)
    (hlaw : ∀ n E, MeasurableSet E → usesPrefix n E →
      μ.real ((fun ω => (W ω,T ω)) ⁻¹' E) =
      ∫ v, E.indicator (D n) v ∂P.prod η)
    (δ : ℕ → ℝ)
    (hcost : ∀ n, (∫ x, |retainedMarginal η (D (n+1)) (S n) x -
      retainedMarginal η (D n) (S n) x| ∂P) ≤ δ n) :
    pathFilter μ q F V m P W δ := by
  let H := fun n => retainedMarginal η (D n) (S n)
  let R := fun n => retainedMarginal η (D (n+1)) (S n)
  have hi (i j : ℕ) := (hd i).indicator (hs j)
  have hm (i j : ℕ) : Integrable (retainedMarginal η (D i) (S j)) P :=
    (hi i j).integral_prod_left
  refine ⟨H,fun n x => R n x - H n x,?_,?_,?_⟩
  · have hh (n : ℕ) : ∀ᵐ x ∂P, H (n+1) x ≤ R n x := by
      filter_upwards [(hi (n+1) (n+1)).prod_right_ae,(hi (n+1) n).prod_right_ae] with x h h'
      apply integral_mono h h'
      intro u
      change (S (n+1)).indicator (D (n+1)) (x,u) ≤ (S n).indicator (D (n+1)) (x,u)
      by_cases he : (x,u) ∈ S (n+1)
      · rw [Set.indicator_of_mem he,Set.indicator_of_mem (hsub n he)]
      rw [Set.indicator_of_notMem he]
      exact Set.indicator_nonneg (fun v _ => hn _ v) _
    filter_upwards [ae_all_iff.mpr hh] with x hx
    refine ⟨by simp [H,retainedMarginal,hs₀,h₀],?_⟩
    intro n
    exact ⟨integral_nonneg fun _ => Set.indicator_nonneg (fun v _ => hn _ v) _,
      (hx n).trans_eq (by ring)⟩
  · intro n
    exact ⟨hm n n,(hm (n+1) n).sub (hm n n),hcost n⟩
  intro n E he hpre
  let C := (Prod.fst ⁻¹' E : Set ((B × (ℕ → A)) × U)) ∩ S n
  have hc : MeasurableSet C := (he.preimage measurable_fst).inter (hs n)
  have hp : usesPrefix n C := by
    intro b u x y h
    exact and_congr (hpre b x y h) (hprefix n b u x y h)
  rw [hlive n]
  refine (hlaw n C hc hp).trans ?_
  rw [integral_prod _ ((hd n).indicator hc),← integral_indicator he]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
    apply integral_congr_ae
    filter_upwards with u
    have hmem : (x,u) ∈ C ↔ (x,u) ∈ S n := ⟨And.right,fun h => ⟨hx,h⟩⟩
    by_cases h : (x,u) ∈ S n
    · simp only [Set.indicator_of_mem (hmem.mpr h),Set.indicator_of_mem h]
    simp only [Set.indicator_of_notMem (mt hmem.mp h),Set.indicator_of_notMem h]
  rw [Set.indicator_of_notMem hx]
  exact integral_eq_zero_of_ae (ae_of_all _ fun u =>
    Set.indicator_of_notMem (show (x,u) ∉ C from fun h => hx h.1) _)

end Irregular
#print axioms Irregular.latent_filter
