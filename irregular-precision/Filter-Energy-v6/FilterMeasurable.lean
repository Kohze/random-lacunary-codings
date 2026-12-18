import FilterData
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A] {s n : ℕ} {R C : ℝ}
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterBlock
variable (d : FilterBlock p q κ s n R C) (F : Incoming A s R) (B : ℝ) (r : ℤ)


theorem measurable_spread {X : Type*} [MeasurableSpace X]
    {K f : X → ℝ → ℝ} {z : X → ℝ}
    (hk : Measurable (Function.uncurry K)) (hf : Measurable (Function.uncurry f))
    (hz : Measurable z) : Measurable fun x => spread (K x) (f x) (z x) := by
  have h : Measurable fun w : X × ℝ => K w.1 (z w.1 - w.2) * f w.1 w.2 :=
    (hk.comp (measurable_fst.prodMk ((hz.comp measurable_fst).sub measurable_snd))).mul hf
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_change {X : Type*} [MeasurableSpace X]
    {K f L : X → ℝ → ℝ} {z : X → ℝ}
    (hk : Measurable (Function.uncurry K)) (hf : Measurable (Function.uncurry f))
    (hl : Measurable (Function.uncurry L))
    (hz : Measurable z) : Measurable fun x => spreadChange (K x) (f x) (L x) (z x) := by
  have h : Measurable fun w : X × ℝ => (K w.1 (z w.1 - w.2) * f w.1 w.2) * (L w.1 w.2 - 1) :=
    ((hk.comp (measurable_fst.prodMk ((hz.comp measurable_fst).sub measurable_snd))).mul hf).mul
      (hl.sub measurable_const)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_initial (w : Letters A) :
    Measurable fun z : Scales × ℝ => spread (d.K z.1) (F.f z.1 w) z.2 := by
  exact measurable_spread (K:=fun z : Scales × ℝ => d.K z.1)
    (f:=fun z : Scales × ℝ => F.f z.1 w)
    (d.hkm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    ((F.slice w).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_snd

def onlineProfile (w : Letters A) (j : ℕ) (z : (Scales × ℝ) × Letters A) (u : ℝ) :=
  cutDensity (F.f z.1.1 w) (d.L z.1.1) s j
    (prefixCap (d.V z.1.1) d.G B r) (u,z.2)

theorem measurable_online (w : Letters A) (j : ℕ) :
    Measurable (Function.uncurry (d.onlineProfile F B r w j)) := by
  have hb (i : ℕ) : Measurable fun x => prefixCap (d.V x) d.G B r i :=
    (((d.hv i).sub measurable_const).sub measurable_const).min
      (measurable_const.add (((d.hv i).sub measurable_const).max measurable_const))
  exact (class_cut_measurable (f:=fun x => F.f x w) (F.slice w) d.hl hb s j).comp
    ((((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)

theorem measurable_level (w : Letters A) (j : ℕ) :
    Measurable fun z : (Scales × ℝ) × Letters A => spread (d.K z.1.1)
      (d.onlineProfile F B r w j z) z.1.2 :=
  measurable_spread (K:=fun z : (Scales × ℝ) × Letters A => d.K z.1.1)
    (d.hkm.comp (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd))
    (d.measurable_online F B r w j) (measurable_snd.comp measurable_fst)

theorem measurable_delta (w : Letters A) (j : ℕ) :
    Measurable fun z : (Scales × ℝ) × Letters A => spreadChange (d.K z.1.1)
      (d.onlineProfile F B r w j z) (fun u => d.L z.1.1 u (j+1) (z.2 (j+1))) z.1.2 :=
  measurable_change (K:=fun z : (Scales × ℝ) × Letters A => d.K z.1.1)
    (L:=fun (z : (Scales × ℝ) × Letters A) u => d.L z.1.1 u (j+1) (z.2 (j+1)))
    (d.hkm.comp (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd))
    (d.measurable_online F B r w j)
    ((d.hl (j+1)).comp
      ((((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd).prodMk
        ((measurable_pi_apply (j+1)).comp (measurable_snd.comp measurable_fst))))
    (measurable_snd.comp measurable_fst)

end FilterBlock
end Irregular
