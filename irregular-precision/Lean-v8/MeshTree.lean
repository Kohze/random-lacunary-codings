import ReverseMesh

open Finset Real
noncomputable section
namespace Irregular

/-- The center and available integer coordinates may depend on all later
    choices in the path. The scale, slab and report cost are fixed per step. -/
structure MeshStep where
  b : ℝ
  p : ℝ
  G : ℝ
  center : List ℤ → ℝ
  grid : List ℤ → Finset ℤ

def meshTax (L : List MeshStep) : ℝ :=
  (L.map fun s => max (s.p - s.G) 0).sum

/-- Start from the terminal step at the right end of the list. -/
def meshPaths : List MeshStep → Finset (List ℤ)
  | [] => {[]}
  | s :: L => (meshPaths L).biUnion fun l => (s.grid l).image fun k => k :: l

def validMesh (P T C : ℝ) (L : List MeshStep) : Prop :=
  ∀ s ∈ L, 1 ≤ s.b ∧ s.b ≤ 2*T ∧
    ∀ l : List ℤ, ∀ k ∈ s.grid l,
      |(k:ℝ)*(s.b^(-P)*exp (-s.p)) - s.center l| ≤ C*T*exp (-s.G) + s.b^(-P)*exp (-s.p)

/-- For the terminal step take G = 0. A nonnegative terminal slab enters
    without clipping, including when that step carries no likelihood. -/
theorem terminal_mesh_tax (s : MeshStep) (hG : s.G = 0) (hp : 0 ≤ s.p) :
    meshTax [s] = s.p := by
  simp [meshTax,hG,max_eq_left hp]

theorem mesh_paths_bound {P T C : ℝ} (hP : 0 ≤ P) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (L : List MeshStep) (h : validMesh P T C L) :
    ((meshPaths L).card:ℝ) ≤ ((2*C+4)*(2*T)^(P+1))^L.length * exp (meshTax L) := by
  induction L with
  | nil => simp [meshPaths,meshTax]
  | cons s L ih =>
    have ht : validMesh P T C L := fun d hd => h d (List.mem_cons_of_mem s hd)
    obtain ⟨hb, hb', hg⟩ := h s List.mem_cons_self
    let W := (2*C+4)*(2*T)^(P+1)
    let R := W * exp (max (s.p-s.G) 0)
    let children := fun l : List ℤ => (s.grid l).image fun k => k :: l
    have hR : 0 ≤ R := by unfold R W; positivity
    have htax : meshTax (s::L) = max (s.p-s.G) 0 + meshTax L := by
      rw [meshTax, List.map_cons, List.sum_cons]
      rfl
    have hchild (l : List ℤ) : ((children l).card:ℝ) ≤ R :=
      (Nat.cast_le.mpr (show (children l).card ≤ (s.grid l).card from card_image_le)).trans
        (reverse_mesh_card (s.grid l) hP hT hb hb' hC (hg l))
    calc
      _ ≤ ((∑ l ∈ meshPaths L, (children l).card : ℕ):ℝ) := by
        rw [meshPaths]
        exact Nat.cast_le.mpr (card_biUnion_le (s := meshPaths L) (t := children))
      _ ≤ ∑ _l ∈ meshPaths L, R := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun l _ => hchild l
      _ = ((meshPaths L).card:ℝ) * R := by rw [sum_const, nsmul_eq_mul]
      _ ≤ W^L.length * exp (meshTax L) * R := mul_le_mul_of_nonneg_right (ih ht) hR
      _ = _ := by
        rw [List.length_cons, pow_succ, htax, exp_add]
        unfold R W
        ring

/-- A linear number of mesh choices in the epoch contributes a quadratic
    additive overhead in the exponent. The constant is independent of all
    centers, slab heights and feasible grids. -/
theorem mesh_paths_epoch {P C : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C) (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ L : List MeshStep, validMesh P ((2:ℝ)^n) C L →
      (L.length:ℝ) ≤ A*((n:ℝ)+1) →
      ((meshPaths L).card:ℝ) ≤ exp (meshTax L + B*((n:ℝ)+1)^2) := by
  let D := log (2*C+4) + (P+1)*log 2
  have hlog : 0 ≤ log (2*C+4) := Real.log_nonneg (by linarith)
  have hD : 0 ≤ D := by
    unfold D
    exact add_nonneg hlog (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  refine ⟨|A| * D, by positivity, ?_⟩
  intro n L hv hL
  let W := (2*C+4)*(2*(2:ℝ)^n)^(P+1)
  have hw : 0 < W := by unfold W; positivity
  have hW : log W ≤ D*((n:ℝ)+1) := by
    unfold W D
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      ← pow_succ', Real.log_pow, Nat.cast_succ]
    linarith only [mul_nonneg hlog (Nat.cast_nonneg (α := ℝ) n)]
  have hL' := hL.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
  have hcost : (L.length:ℝ)*log W ≤ |A| * D*((n:ℝ)+1)^2 := by
    calc
      _ ≤ (L.length:ℝ) * (D*((n:ℝ)+1)) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ ≤ (|A| * ((n:ℝ)+1)) * (D*((n:ℝ)+1)) := mul_le_mul_of_nonneg_right hL' (by positivity)
      _ = _ := by ring
  apply (mesh_paths_bound hP (one_le_pow₀ (by norm_num)) hC L hv).trans
  change W^L.length * exp (meshTax L) ≤ _
  rw [mul_comm, exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (show W^L.length = exp ((L.length:ℝ) * log W) by
    rw [Real.exp_nat_mul,Real.exp_log hw]).trans_le (Real.exp_le_exp.mpr hcost)

end Irregular
