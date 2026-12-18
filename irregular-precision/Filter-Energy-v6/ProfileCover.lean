import FilterChain
import ClassRange
import ClassSum
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]


def extendWord {i : ℕ} (u : Fin i → ℤ) (j : ℕ) := if h : j < i then u ⟨j,h⟩ else 0

namespace FilterChain
variable (d : FilterChain p q κ)

/-- A pointwise deterministic range of possible class integers. -/
def Covers (S : ℕ → Finset ℤ) : Prop := ∀ i x u y r,
  (u,y) ∈ finalClass ((d.block i).L x) (d.block i).hsn ((d.block i).V x)
    (d.block i).G r → r ∈ S i

theorem covers_range (L D : ℕ → ℝ) (hl : ∀ i, 0 ≤ L i) (hd : ∀ i, 0 ≤ D i)
    (hg : ∀ i, 0 ≤ (d.block i).G)
    (hL : ∀ i x u, ∀ j ∈ Icc (d.s i) (d.n i), ∀ y,
      |log ((d.block i).L x u j y)| ≤ L i)
    (hV : ∀ i x, ∀ j ∈ Icc (d.s i) (d.n i), |(d.block i).V x j| ≤ D i) :
    d.Covers (fun i => classRange (d.n i) (L i) (D i)) := by
  intro i x u y r hr
  have h := class_index_mem (d.block i).hsn ((d.block i).L x) ((d.block i).V x)
    (d.block i).G u y (hl i) (hd i) (hg i) (fun j hj => hL i x u j hj _) (hV i x)
  exact Eq.mp (congrArg (fun a => a ∈ classRange (d.n i) (L i) (D i))
    (show _ = r from hr)) h

theorem profile_zero {S : ℕ → Finset ℤ} (hc : d.Covers S) (r : ℕ → ℤ)
    (i : ℕ) (h : ∃ j < i, r j ∉ S j) (x : Scales) (y : Letters A) (z : ℝ) :
    (d.profile r i).f x y z = 0 := by
  induction i generalizing z with
  | zero => obtain ⟨j,hj,_⟩ := h; omega
  | succ i ih =>
    rw [profile]
    let b := d.block i
    let E := finalClass (b.L x) b.hsn (b.V x) b.G (r i)
    let F := classOutput ((d.profile r i).f x y) (b.L x) (d.s i) (d.n i)
      (b.V x) (historyCharge r i) E y
    have hz (u : ℝ) : F u = 0 := by
      by_cases he : (u,y) ∈ E
      · have hm := hc i x u y _ he
        have h' : ∃ j < i, r j ∉ S j := by
          obtain ⟨j,hj,hw⟩ := h
          by_cases hji : j = i
          · subst j; exact (hw hm).elim
          exact ⟨j,by omega,hw⟩
        simp [F,classOutput,cutDensity,Set.indicator,ih h']
      exact Set.indicator_of_notMem he _
    change spread (b.K x) F z = 0
    simp [spread,hz]

theorem profile_outside {S : ℕ → Finset ℤ} (hc : d.Covers S) {i : ℕ}
    (u : Fin i → ℤ) (hu : u ∉ classWords i S) (x : Scales) (y : Letters A) (z : ℝ) :
    (d.profile (extendWord u) i).f x y z = 0 := by
  apply d.profile_zero hc
  simp only [classWords,Fintype.mem_piFinset] at hu
  push Not at hu
  obtain ⟨j,hj⟩ := hu
  exact ⟨j.val,j.isLt,by simpa [extendWord,j.isLt] using hj⟩

end FilterChain
end Irregular
