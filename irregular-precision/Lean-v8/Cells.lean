import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Finset Filter Real
noncomputable section

namespace Irregular

/-- The integer height and time cell of a single test in Theorem 10.
The time coordinate is already logarithmic. -/
def cellLevel (z : ℝ) : ℤ := max 1 ⌊(max z 0) ^ 2⌋

def oneCell (z x : ℝ) : ℤ × ℤ := (cellLevel z, ⌊(cellLevel z : ℝ) * x⌋)

/-- Multiplicities are removed by taking a finite image. -/
def occupiedCells {ι : Type*} (s : Finset ι) (z x : ι → ℝ) : Finset (ℤ × ℤ) :=
  s.image fun t => oneCell (z t) (x t)

def cellMass {ι : Type*} (w : ℤ → ℝ) (s : Finset ι) (z x : ι → ℝ) : ℝ :=
  ∑ c ∈ occupiedCells s z x, w c.1

private lemma clipped_shift {a b D : ℤ} (h : 0 ≤ D) (hab : a ≤ b + D) :
    max 1 a ≤ max 1 b + D := by omega

theorem cell_level_bound {z v : ℝ} {D : ℤ} (hD : 0 ≤ D)
    (hz : |(max v 0)^2 - (max z 0)^2| ≤ (D : ℝ)) :
    |cellLevel v - cellLevel z| ≤ D := by
  have hz' := abs_le.mp hz
  have h1 : ⌊(max v 0)^2⌋ ≤ ⌊(max z 0)^2⌋ + D := by
    rw [← Int.floor_add_intCast]
    exact Int.floor_mono (by linarith)
  have h2 : ⌊(max z 0)^2⌋ ≤ ⌊(max v 0)^2⌋ + D := by
    rw [← Int.floor_add_intCast]
    exact Int.floor_mono (by linarith)
  unfold cellLevel
  have := clipped_shift hD h1
  have := clipped_shift hD h2
  rw [abs_le]
  omega

private def jumpCodes (D : ℤ) :=
  (Icc (-D) D) ×ˢ (Icc (-(2*D+1)) (2*D+1))

private def shiftedCell (a : ℝ) (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ :=
  let k := max 1 (p.1.1 + p.2.1)
  (k, ⌊(k : ℝ) * ((p.1.2 : ℝ) / (p.1.1 : ℝ) + a)⌋ + p.2.2)

private lemma shift_coord_bound {h k D : ℤ} {x y a : ℝ}
    (hD : 0 ≤ D) (hh : 1 ≤ h) (hk : 1 ≤ k) (hd : |k-h| ≤ D)
    (he : (k : ℝ) * |y-x-a| ≤ (D : ℝ)) :
    |⌊(k : ℝ)*y⌋ - ⌊(k : ℝ) * ((⌊(h : ℝ)*x⌋ : ℝ) / (h : ℝ) + a)⌋| ≤ 2*D+1 := by
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hp : 0 < (h : ℝ) := by linarith
  have kp : 0 ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
  have d0 : 0 ≤ (D : ℝ) := by exact_mod_cast hD
  have kd : (k : ℝ) - h ≤ (D : ℝ) := by exact_mod_cast (abs_le.mp hd).2
  have kr : (k : ℝ) / h ≤ 1 + D := by
    rw [div_le_iff₀ hp]
    nlinarith
  let c : ℝ := ⌊(h : ℝ) * x⌋
  have l : 0 ≤ (h : ℝ)*x - c := sub_nonneg.mpr (Int.floor_le _)
  have u : (h : ℝ)*x - c ≤ 1 := by
    unfold c
    linarith [Int.lt_floor_add_one ((h : ℝ)*x)]
  have id : (k : ℝ)*y - k*(c/h + a) = k*(y-x-a) + (k/h : ℝ)*(h*x-c) := by
    field_simp
    ring
  have bound : |(k : ℝ)*y - k*(c/h + a)| ≤ (↑(2*D+1 : ℤ) : ℝ) := by
    rw [id]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg kp, abs_mul, abs_of_nonneg (div_nonneg kp hp.le),
      abs_of_nonneg l]
    have hmul := mul_le_mul_of_nonneg_left u (div_nonneg kp hp.le)
    push_cast
    linarith
  have h' := abs_le.mp bound
  rw [abs_le]
  constructor
  · have hl := Int.floor_mono (show (k : ℝ)*(c/h + a) ≤ k*y + (↑(2*D+1 : ℤ) : ℝ) by linarith)
    rw [Int.floor_add_intCast] at hl
    change -(2*D+1) ≤ ⌊(k : ℝ)*y⌋ - ⌊(k : ℝ)*(c/h + a)⌋
    omega
  · have hu := Int.floor_mono (show (k : ℝ)*y ≤ k*(c/h + a) + (↑(2*D+1 : ℤ) : ℝ) by linarith)
    rw [Int.floor_add_intCast] at hu
    change ⌊(k : ℝ)*y⌋ - ⌊(k : ℝ)*(c/h + a)⌋ ≤ 2*D+1
    omega

private lemma cell_cover {ι : Type*} (s : Finset ι) (z x v y : ι → ℝ)
    {D : ℤ} (hD : 0 ≤ D) (a : ℝ)
    (hz : ∀ t ∈ s, |(max (v t) 0)^2 - (max (z t) 0)^2| ≤ (D : ℝ))
    (he : ∀ t ∈ s, (cellLevel (v t) : ℝ) * |y t-x t-a| ≤ (D : ℝ)) :
    occupiedCells s v y ⊆ ((occupiedCells s z x) ×ˢ jumpCodes D).image (shiftedCell a) := by
  intro p hp
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  let h := cellLevel (z t)
  let k := cellLevel (v t)
  have hh : 1 ≤ h := le_max_left _ _
  have hk : 1 ≤ k := le_max_left _ _
  have hd : |k-h| ≤ D := cell_level_bound hD (hz t ht)
  let b := ⌊(k : ℝ) * ((⌊(h : ℝ)*x t⌋ : ℝ) / (h : ℝ) + a)⌋
  have h2 : |⌊(k : ℝ)*y t⌋ - b| ≤ 2*D+1 := shift_coord_bound hD hh hk hd (he t ht)
  refine mem_image.mpr ⟨(oneCell (z t) (x t), (k-h,⌊(k : ℝ)*y t⌋-b)), ?_, ?_⟩
  · exact mem_product.mpr ⟨mem_image.mpr ⟨t,ht,rfl⟩,mem_product.mpr
        ⟨mem_Icc.mpr (abs_le.mp hd),mem_Icc.mpr (abs_le.mp h2)⟩⟩
  · have hkh : max 1 (h+(k-h)) = k := by omega
    change (max 1 (h+(k-h)), ⌊((max 1 (h+(k-h)) : ℤ) : ℝ) *
      ((⌊(h : ℝ)*x t⌋ : ℝ) / (h : ℝ) + a)⌋ + (⌊(k : ℝ)*y t⌋-b)) = (k, ⌊(k : ℝ)*y t⌋)
    rw [hkh]
    change (k,b+(⌊(k : ℝ)*y t⌋-b)) = _
    rw [add_sub_cancel]


/-- Uniform degree times weight loss in one direction. -/
def cellFactor (D : ℤ) (C : ℝ) := ((jumpCodes D).card : ℝ) * C

/-- Bounded displacement of squared positive heights and log times implies
a finite comparison, including multiplicities of candidate cell codes. -/
theorem cell_mass_compare {ι : Type*} (s : Finset ι) (z x v y : ι → ℝ)
    (w : ℤ → ℝ) (hw : ∀ h, 0 ≤ w h) {D : ℤ} (hD : 0 ≤ D) {C : ℝ}
    (hwc : ∀ h k : ℤ, 1 ≤ h → 1 ≤ k → |k-h| ≤ D → w k ≤ C * w h)
    (a : ℝ)
    (hz : ∀ t ∈ s, |(max (v t) 0)^2 - (max (z t) 0)^2| ≤ (D : ℝ))
    (he : ∀ t ∈ s, (cellLevel (v t) : ℝ) * |y t-x t-a| ≤ (D : ℝ)) :
    cellMass w s v y ≤ cellFactor D C * cellMass w s z x := by
  let S := occupiedCells s z x
  let f (c : ℤ × ℤ) := w c.1
  calc
    cellMass w s v y ≤ ∑ c ∈ ((S ×ˢ jumpCodes D).image (shiftedCell a)), f c :=
      sum_le_sum_of_subset_of_nonneg (cell_cover s z x v y hD a hz he)
        (fun c _ _ => hw c.1)
    _ ≤ ∑ p ∈ S ×ˢ jumpCodes D, f (shiftedCell a p) :=
      sum_image_le_of_nonneg (fun c _ => hw c.1)
    _ ≤ ∑ p ∈ S ×ˢ jumpCodes D, C * w p.1.1 := by
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨hc,hcode⟩ := mem_product.mp hp
      have hh : 1 ≤ p.1.1 := by
        obtain ⟨t,_,ht⟩ := mem_image.mp hc
        rw [← ht]
        exact le_max_left _ _
      have hd := mem_Icc.mp (mem_product.mp hcode).1
      apply hwc p.1.1 _ hh (le_max_left _ _)
      change |max 1 (p.1.1 + p.2.1) - p.1.1| ≤ D
      rw [abs_le]
      omega
    _ = cellFactor D C * cellMass w s z x := by
      rw [sum_product]
      simp only [sum_const, nsmul_eq_mul]
      unfold cellMass cellFactor
      simp only [← mul_sum, mul_assoc]
      rfl

/-- Infinite version of the cell comparison. The origin shift may change
by block. No assumption on the number of tests or their spacing. -/
theorem occupied_series_iff {ι : Type*} (s : ℕ → Finset ι) (z x v y : ℕ → ι → ℝ)
    (w : ℤ → ℝ) (hw : ∀ h, 0 ≤ w h) {D : ℤ} (hD : 0 ≤ D) {C : ℝ}
    (hwc : ∀ h k : ℤ, 1 ≤ h → 1 ≤ k → |k-h| ≤ D → w k ≤ C * w h)
    (a : ℕ → ℝ)
    (hh : ∀ᶠ i in atTop, ∀ t ∈ s i,
      |(max (v i t) 0)^2 - (max (z i t) 0)^2| ≤ (D : ℝ) ∧
      (cellLevel (v i t) : ℝ) * |y i t-x i t-a i| ≤ (D : ℝ) ∧
      (cellLevel (z i t) : ℝ) * |y i t-x i t-a i| ≤ (D : ℝ)) :
    Summable (fun i => cellMass w (s i) (v i) (y i)) ↔
    Summable (fun i => cellMass w (s i) (z i) (x i)) := by
  have hp (r q : ℕ → ι → ℝ) (i : ℕ) : 0 ≤ cellMass w (s i) (r i) (q i) :=
    sum_nonneg (fun _ _ => hw _)
  constructor
  · intro hs
    refine Summable.of_norm_bounded_eventually_nat (hs.mul_left (cellFactor D C)) ?_
    filter_upwards [hh] with i hi
    rw [Real.norm_of_nonneg (hp z x i)]
    refine cell_mass_compare _ _ _ _ _ w hw hD hwc (-a i) ?_ ?_
    · intro t ht
      rw [abs_sub_comm]
      exact (hi t ht).1
    · intro t ht
      rw [show x i t - y i t - -a i = -(y i t - x i t - a i) by ring, abs_neg]
      exact (hi t ht).2.2
  · intro hs
    refine Summable.of_norm_bounded_eventually_nat (hs.mul_left (cellFactor D C)) ?_
    filter_upwards [hh] with i hi
    rw [Real.norm_of_nonneg (hp v y i)]
    exact cell_mass_compare _ _ _ _ _ w hw hD hwc (a i) (fun t ht => (hi t ht).1)
      (fun t ht => (hi t ht).2.1)

end Irregular
