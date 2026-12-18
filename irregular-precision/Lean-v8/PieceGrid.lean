import ScheduleNear

open Filter Real Finset
noncomputable section
namespace Irregular

/-- Full pieces followed by a possibly shorter remainder. -/
def pieceLength (l : ℕ) := ⌈(2:ℝ)^((l:ℝ)*(17/20))⌉₊
def pieceCount (l : ℕ) := 2^l / pieceLength l
def pieceDate (l k : ℕ) := 2^l + k * pieceLength l
def pieceBase (l t : ℕ) := pieceDate l ((t - 2^l) / pieceLength l)

theorem piece_length_bounds (l : ℕ) : 0 < pieceLength l ∧
    (pieceLength l : ℝ) ≤ 2 * (2:ℝ)^((l:ℝ)*(17/20)) := by
  have h : 1 ≤ (2:ℝ)^((l:ℝ)*(17/20)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  unfold pieceLength
  exact ⟨Nat.ceil_pos.mpr (by linarith), by linarith [Nat.ceil_lt_add_one (show 0 ≤ (2:ℝ)^((l:ℝ)*(17/20)) from by positivity)]⟩

theorem piece_count_bound (l : ℕ) :
    (pieceCount l : ℝ) ≤ (2:ℝ)^((l:ℝ)*(3/20)) := by
  have h : (pieceCount l : ℝ) * pieceLength l ≤ (2:ℝ)^l := by
    exact_mod_cast Nat.div_mul_le_self (2^l) (pieceLength l)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < pieceLength l by
    exact_mod_cast (piece_length_bounds l).1)
  refine h.trans ?_
  have he : (2:ℝ)^l = (2:ℝ)^((l:ℝ)*(3/20)) * (2:ℝ)^((l:ℝ)*(17/20)) := by
    rw [← Real.rpow_add (by norm_num), show (l:ℝ)*(3/20)+(l:ℝ)*(17/20) = l by ring,
      Real.rpow_natCast]
  rw [he]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

theorem piece_base_bounds {l t : ℕ} (ht : 2^l ≤ t) :
    2^l ≤ pieceBase l t ∧ pieceBase l t ≤ t ∧ t - pieceBase l t < pieceLength l := by
  have hd := (piece_length_bounds l).1
  have h := Nat.div_add_mod (t-2^l) (pieceLength l)
  have hm := Nat.mod_lt (t-2^l) hd
  unfold pieceBase pieceDate
  rw [mul_comm]
  omega

def pieceError (f g : ℕ → ℝ) (l k : ℕ) :=
  |(f (pieceDate l (k+1)) - f (pieceDate l k)) -
    (g (pieceDate l (k+1)) - g (pieceDate l k))|

def oscillation (f : ℕ → ℝ) (l t : ℕ) := f t - f (pieceBase l t)

/-- Only completed pieces need endpoint couplings. For an arbitrary prefix,
    the last partial piece incurs one local fluctuation for each process. -/
theorem piece_triangle (f g : ℕ → ℝ) (l t : ℕ) (ht : t ≤ 2^(l+1)) :
    |(f t - g t) - (f (2^l) - g (2^l))| ≤
      (∑ k ∈ range (pieceCount l), pieceError f g l k) +
        (|oscillation f l t| + |oscillation g l t|) := by
  let j := (t - 2^l) / pieceLength l
  have hj : j ≤ pieceCount l := by
    rw [pow_succ] at ht
    exact Nat.div_le_div_right (by omega : t - 2^l ≤ 2^l)
  have he (r : ℕ) : |(f (pieceDate l r) - g (pieceDate l r)) -
      (f (2^l) - g (2^l))| ≤ ∑ k ∈ range r, pieceError f g l k := by
    induction r with
    | zero => simp [pieceDate]
    | succ r ih =>
      rw [sum_range_succ, add_comm _ (pieceError f g l r)]
      refine (abs_sub_le _ (f (pieceDate l r) - g (pieceDate l r)) _).trans
        (add_le_add ?_ ih)
      unfold pieceError
      rw [sub_sub_sub_comm]
  have hu := (he j).trans (sum_le_sum_of_subset_of_nonneg (range_mono hj)
    (fun i _ _ => abs_nonneg _))
  rw [add_comm]
  refine (abs_sub_le _ (f (pieceBase l t) - g (pieceBase l t)) _).trans (add_le_add ?_ hu)
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

end Irregular
