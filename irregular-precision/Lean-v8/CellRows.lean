import Cells
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open Finset Real
noncomputable section
namespace Irregular

/-- Use the column of the anchor at the *other* cell's level as origin.
    Thus absolute translations of the time coordinates do not enter the bound. -/
def rowOffset (c : ℤ × ℤ) (x : ℤ × ℤ → ℝ) (d : ℤ × ℤ) : ℤ × ℤ :=
  (d.1 - c.1, d.2 - ⌊(d.1:ℝ) * x c⌋)

theorem row_offset_injective (c : ℤ × ℤ) (x : ℤ × ℤ → ℝ) :
    Function.Injective (rowOffset c x) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have h₁ : i - c.1 = j - c.1 := congrArg Prod.fst h
  obtain rfl := sub_left_inj.mp h₁
  have h₂ : u - ⌊(i:ℝ) * x c⌋ = v - ⌊(i:ℝ) * x c⌋ := congrArg Prod.snd h
  exact Prod.ext rfl (sub_left_inj.mp h₂)

theorem row_offset_distance (c d : ℤ × ℤ) (x : ℤ × ℤ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hc : 1 ≤ c.1) (hd : c.1 ≤ d.1) (hf : d.2 = ⌊(d.1:ℝ)*x d⌋)
    (hx : |x d - x c| ≤ L) :
    |((rowOffset c x d).1:ℝ)| + |((rowOffset c x d).2:ℝ)| ≤
      1 + (1+L)*(((d.1:ℝ)-c.1) + (c.1:ℝ)*|x d - x c|) := by
  have hc' : 1 ≤ (c.1:ℝ) := by exact_mod_cast hc
  have hd' : (c.1:ℝ) ≤ d.1 := by exact_mod_cast hd
  have he : |(⌊(d.1:ℝ)*x d⌋:ℝ) - ⌊(d.1:ℝ)*x c⌋| ≤
      1 + |(d.1:ℝ)*x d - d.1*x c| := by
    have hh := abs_le.mp (le_refl |(d.1:ℝ)*x d - d.1*x c|)
    rw [abs_le]
    constructor <;> linarith [Int.floor_le ((d.1:ℝ)*x d), Int.floor_le ((d.1:ℝ)*x c),
      Int.lt_floor_add_one ((d.1:ℝ)*x d), Int.lt_floor_add_one ((d.1:ℝ)*x c)]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (d.1:ℝ))] at he
  dsimp only [rowOffset]
  rw [Int.cast_sub, Int.cast_sub, hf, abs_of_nonneg (sub_nonneg.mpr hd')]
  have hu := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hd')
  have hv : 0 ≤ L*(c.1:ℝ)*|x d - x c| := by positivity
  linarith only [hu, hv, he]

theorem row_weight_summable {b : ℝ} (hb : 0 < b) :
    Summable (fun i : ℤ => exp (|(i:ℝ)| * (-b))) := by
  have hs : Summable fun i : ℕ => exp ((i:ℝ) * (-b)) := by
    simp_rw [Real.exp_nat_mul]
    exact summable_geometric_of_lt_one (exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.cast_nonneg, Int.cast_natCast, Int.cast_neg, abs_neg, Nat.abs_cast] using
    And.intro hs hs

/-- A uniform upper-triangular row bound for the occupied-cell pair estimate. -/
theorem cell_row_bound {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (ℤ × ℤ)) (x : ℤ × ℤ → ℝ),
      (∀ c ∈ s, 1 ≤ c.1) →
      (∀ c ∈ s, c.2 = ⌊(c.1:ℝ)*x c⌋) →
      (∀ c ∈ s, ∀ d ∈ s, |x c - x d| ≤ L) →
      ∀ c ∈ s, (∑ d ∈ s.filter (fun d => c.1 ≤ d.1),
        exp (-a * (((d.1:ℝ)-c.1) + (c.1:ℝ)*|x d - x c|))) ≤ C := by
  let b := a/(1+L)
  have hb : 0 < b := by unfold b; positivity
  have hba : b*(1+L) = a := div_mul_cancel₀ _ (by positivity)
  let f := fun i : ℤ => exp (|(i:ℝ)| * (-b))
  let w := fun p : ℤ × ℤ => exp b * (f p.1 * f p.2)
  have hf : Summable f := row_weight_summable hb
  have hf0 : 0 ≤ f := fun _ => (exp_pos _).le
  have hw : Summable w := (hf.mul_of_nonneg hf hf0 hf0).mul_left (exp b)
  have hw0 (p) : 0 ≤ w p := mul_nonneg (exp_pos _).le (mul_nonneg (hf0 _) (hf0 _))
  refine ⟨(∑' p, w p) + 1, add_pos_of_nonneg_of_pos (tsum_nonneg hw0) zero_lt_one, ?_⟩
  intro s x hc hfloor hx c hcs
  let T := s.filter (fun d => c.1 ≤ d.1)
  apply le_add_of_le_of_nonneg _ zero_le_one
  refine le_trans ?_ (hw.sum_le_tsum (T.image (rowOffset c x)) (fun p _ => hw0 p))
  rw [sum_image (row_offset_injective c x).injOn]
  apply sum_le_sum
  intro d hd
  obtain ⟨hds,hcd⟩ := mem_filter.mp hd
  have h := row_offset_distance c d x hL (hc c hcs) hcd (hfloor d hds) (hx d hds c hcs)
  have h' := mul_le_mul_of_nonneg_left h hb.le
  rw [mul_add b 1, ← mul_assoc b (1+L), hba] at h'
  unfold w f
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [h']

end Irregular
