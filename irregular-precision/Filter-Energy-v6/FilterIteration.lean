import FilterAdvance
import HistoryTransfer
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A] {s n : ℕ} {R C : ℝ}
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterBlock
variable (d : FilterBlock p q κ s n R C) (F : Incoming A s R) (B : ℝ) (r : ℤ)


def factor := d.D₀ ^ 2 + ((n-s:ℕ):ℝ) * d.M * exp (r:ℝ)

variable [Countable A] [MeasurableSingletonClass A]

theorem frozen_bound (w : Letters A)
    (hI : Integrable (fun z : Scales × ℝ => F.f z.1 w z.2 ^ 2)
      ((Measure.infinitePi p).prod volume)) :
    let H := fun z : (Scales × ℝ) × Letters A => d.result F B r z.1.1 w z.2 z.1.2
    Integrable (fun z => H z ^ 2) (jointLaw p q) ∧
    (∫ z, H z ^ 2 ∂jointLaw p q) ≤ d.factor r *
      ∫ v, F.f v.1 w v.2 ^ 2 ∂(Measure.infinitePi p).prod volume := by
  intro H
  rw [integral_prod _ hI]
  exact stream_block p q (fun x => d.path F B r x w w 0) (D₀:=d.D₀) (G:=d.G)
    (M:=d.M) (R:=R) (fun _ => le_rfl) (fun _ => rfl) d.hk d.hk₁
    (d.measurable_initial F w) d.S d.hs d.T d.D d.g d.hg d.ht d.a d.b d.ρ d.ψ d.hd d.hK
    d.hr d.hrn d.hrp d.W d.U d.hw d.hc d.hM d.hv measurable_const d.hl d.hi d.hm
    (F.slice w) hI (fun x => F.support x w) (F.past w) d.hscale (fun _ _ _ => rfl) d.hlaw
    (d.measurable_level F B r w) (d.measurable_delta F B r w)
    (d.result_measurable F B r (fun _ => w) measurable_const)

theorem advance_bound (hI : F.finite p q) :
    (d.advance F B r).finite p q ∧
      (d.advance F B r).energy p q ≤ d.factor r * F.energy p q := by
  apply history_transfer ((Measure.infinitePi p).prod volume) q s
    (d.advance F B r).value F.value (d.advance F B r).joint hI
  unfold Incoming.finite jointLaw at hI
  filter_upwards [hI.prod_left_ae] with w hw
  have he (z : (Scales × ℝ) × Letters A) :
      (d.advance F B r).value (z.1,spliceWord s (w,z.2)) =
      d.result F B r z.1.1 w z.2 z.1.2 :=
    congrFun (d.advance_splice F B r z.1.1 w z.2) z.1.2
  simp only [he]
  exact d.frozen_bound F B r w hw

end FilterBlock
end Irregular
