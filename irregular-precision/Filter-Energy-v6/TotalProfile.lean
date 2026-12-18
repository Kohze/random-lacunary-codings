import TotalEnergy
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable (d : FilterChain p q κ) {S : ℕ → Finset ℤ}

def rawTerm (i t : ℕ) (w : Fin i → ℤ) (x : Scales) (y : Letters A) (u : ℝ) :=
  cutDensity ((d.profile (extendWord w) i).f x y) ((d.block i).L x) (d.s i) t
    (budgetCap ((d.block i).V x) (historyCharge (extendWord w) i)) (u,y)

/-- Total density at t before the next innovation. -/
def rawTotal (i t : ℕ) (x : Scales) (y : Letters A) (u : ℝ) :=
  ∑' w : Fin i → ℤ, d.rawTerm i t w x y u

theorem weighted_eq (i t : ℕ) (x : Scales) (y : Letters A) (u : ℝ) :
    d.weightedTotal i t ((x,u),y) = exp (-((d.block i).V x t)/2) * d.rawTotal i t x y u := by
  unfold rawTotal
  rw [← tsum_mul_left]
  rfl

theorem raw_joint (hc : d.Covers S) (i t : ℕ) :
    Measurable fun z : (Scales × Letters A) × ℝ => d.rawTotal i t z.1.1 z.1.2 z.2 := by
  have hm : Measurable (d.weightedTotal i t) := by
    rw [d.weightedTotal_eq hc]
    exact Finset.measurable_fun_sum _ fun w _ => d.historyTerm_measurable i t w
  have he (x : Scales) (y : Letters A) (u : ℝ) :
      d.rawTotal i t x y u =
      d.weightedTotal i t ((x,u),y) / exp (-((d.block i).V x t)/2) := by
    rw [d.weighted_eq,mul_div_cancel_left₀ _ (exp_pos _).ne']
  simp_rw [he]
  exact (hm.comp (show Measurable (fun z : (Scales × Letters A) × ℝ =>
    ((z.1.1,z.2),z.1.2)) by fun_prop)).div (Real.measurable_exp.comp
    ((((d.block i).hv t).comp (measurable_fst.comp measurable_fst)).neg.div_const 2))

theorem raw_support (i t : ℕ) (x : Scales) (y : Letters A) (u : ℝ)
    (hu : u ∉ Set.Icc (-(d.R i)) (d.R i)) : d.rawTotal i t x y u = 0 := by
  have hw (w : Fin i → ℤ) : d.rawTerm i t w x y u = 0 := by
    have h := (d.profile (extendWord w) i).support x y u hu
    simp [rawTerm,cutDensity,Set.indicator,h]
  simp [rawTotal,hw]

theorem raw_past (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (x x' : Scales) (y y' : Letters A)
    (hx : ∀ j, j ≤ t → x j = x' j) (hy : ∀ j, j ≤ t → y j = y' j) :
    d.rawTotal i t x y = d.rawTotal i t x' y' := by
  funext u
  apply tsum_congr
  intro w
  let F := d.profile (extendWord w) i
  let b := d.block i
  let B := historyCharge (extendWord w) i
  obtain ⟨hst,htn⟩ := mem_Icc.mp ht
  have hs : UsesThrough t (fun x => F.f x y) :=
    fun a a' h => F.past y a a' fun j hj => h j (hj.trans hst)
  have hl (j) (hj : j ∈ Icc (d.s i) t) : UsesThrough t (fun x u => b.L x u j) :=
    fun a a' h => b.hlaw j (Icc_subset_Icc le_rfl htn hj) a a' fun k hk =>
      h k (hk.trans (mem_Icc.mp hj).2)
  have hb (j) (hj : j ∈ Icc (d.s i) t) :
      UsesThrough t (fun x => budgetCap (b.V x) B j) := by
    intro a a' h
    have hV : b.V a j = b.V a' j :=
      b.hscale j (Icc_subset_Icc le_rfl htn hj) a a' fun k hk =>
        h k (hk.trans (mem_Icc.mp hj).2)
    simp only [budgetCap,hV]
  have he := cut_past (fun a => F.f a y) b.L (fun a => budgetCap (b.V a) B)
    hs hl hb x x' y y' hx hy u
  rw [F.prior x' y y' (fun j hj => hy j (hj.le.trans hst))] at he
  exact he

end FilterChain
end Irregular
