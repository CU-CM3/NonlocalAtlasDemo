module

public import Applications.N5Cubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A complete scalar mesh sequence with asymmetric moment fitting

Independent example for the conditional N5 refinement result. On the
interval (0,1) use h = 1/(2k+4), δ = 4h, the offsets -2h, 0 and 3h,
and prescribe x³ at all exterior nodes. The exact continuum row is
-2x. The two quadratic barriers below also resolve the leading constant
of the discrete solution error.
-/

@[expose] public section
noncomputable section
namespace Applications.N5CubicMesh
open MeasureTheory hiding extend
open Metric Filter Topology NonlocalKernel.DiscreteComparison
  Applications.N5Cubic Applications.N5Compatibility

def h (k : ℕ) : ℝ := 1 / (2*k + 4)
def radius (k : ℕ) : ℝ := 4 * h k
def grid (k : ℕ) : Finset ℝ :=
  (Finset.Icc (1:ℤ) (2*k+3)).image fun i : ℤ => (i:ℝ) * h k

theorem h_pos (k : ℕ) : 0 < h k := by unfold h; positivity
theorem radius_pos (k : ℕ) : 0 < radius k := mul_pos (by norm_num) (h_pos k)

theorem radius_le (k : ℕ) : radius k ≤ 1 := by
  rw [radius, h, mul_one_div, div_le_iff₀ (by positivity)]
  have h0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  linarith

theorem h_limit : Tendsto h atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (2*(k:ℝ) + 4)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) _ tendsto_natCast_atTop_atTop
    intro k
    have h0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    linarith
  exact ht.const_div_atTop 1

theorem radius_limit : Tendsto radius atTop (𝓝 0) := by
  unfold radius
  simpa using h_limit.const_mul 4

theorem center (k : ℕ) : (1/2:ℝ) ∈ grid k := by
  apply Finset.mem_image.mpr
  refine ⟨(k:ℤ)+2, Finset.mem_Icc.mpr (by omega), ?_⟩
  push_cast
  unfold h
  field_simp
  ring

theorem inside_grid (k : ℕ) {x : ℝ} (hx : x ∈ grid k) : 0 < x ∧ x < 1 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hbounds := Finset.mem_Icc.mp hi
  have h0 : 0 < (i:ℝ) := Int.cast_pos.mpr (by omega)
  have h1 : (i:ℝ) < 2*k+4 := by exact_mod_cast (by omega : i < 2*(k:ℤ)+4)
  exact ⟨mul_pos h0 (h_pos k), by
    rw [h, mul_one_div, div_lt_iff₀ (by positivity), one_mul]
    exact h1⟩

theorem grid_of_interior (k : ℕ) (i : ℤ)
    (h0 : 0 < (i:ℝ) * h k) (h1 : (i:ℝ) * h k < 1) : (i:ℝ) * h k ∈ grid k := by
  have hi : 0 < i := Int.cast_pos.mp (pos_of_mul_pos_left h0 (h_pos k).le)
  rw [h, mul_one_div, div_lt_iff₀ (by positivity), one_mul] at h1
  have hj : i < 2*(k:ℤ)+4 := by exact_mod_cast h1
  exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr (by omega), rfl⟩

/-- A shifted parabola is positive on a collar of width r. -/
def cap (r x : ℝ) : ℝ := (x+r) * (1+r-x)

theorem cap_upper (r x : ℝ) : cap r x ≤ 1/4 + r + r^2 := by
  unfold cap
  nlinarith [sq_nonneg (x - 1/2)]

theorem cap_row {d : ℝ} (hd : 0 < d) (r x : ℝ) :
    op (row d) (node d) 0 (cap r) x = 2/3 := by
  rw [action hd]
  unfold cap
  field_simp
  ring

theorem row_order {d x : ℝ} (hd : 0 < d) {a b : ℝ → ℝ} (he : a x = b x)
    (hl : b (x-d/2) ≤ a (x-d/2)) (hr : b (x+3*d/4) ≤ a (x+3*d/4)) :
    op (row d) (node d) 0 a x ≤ op (row d) (node d) 0 b x := by
  rw [action hd, action hd, he]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith

theorem clipped_small (k : ℕ) {x : ℝ} (hx : x ∈ grid k) :
    restricted (grid k) (row (radius k)) (node (radius k)) 0 (cap 0) x ≤ 2/3 := by
  have hle (j : ℤ) : cap 0 (j*h k) ≤ extend (grid k) (cap 0) (j*h k) := by
    rw [extend]
    split
    · exact le_rfl
    · next hh =>
      rw [cap, add_zero, add_zero]
      rcases le_or_gt ((j:ℝ)*h k) 0 with h0 | h0
      · exact mul_nonpos_of_nonpos_of_nonneg h0 (by linarith)
      · have h1 : 1 ≤ (j:ℝ)*h k := le_of_not_gt fun h =>
          hh (grid_of_interior k j h0 h)
        exact mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith)
  rw [restricted, ← cap_row (radius_pos k) 0 x]
  refine row_order (radius_pos k) (by simp [extend, hx]) ?_ ?_
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [show (i:ℝ)*h k - radius k/2 = ((i-2:ℤ):ℝ)*h k by
      push_cast; unfold radius; ring]
    exact hle _
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [show (i:ℝ)*h k + 3*radius k/4 = ((i+3:ℤ):ℝ)*h k by
      push_cast; unfold radius; ring]
    exact hle _

theorem clipped_large (k : ℕ) {x : ℝ} (hx : x ∈ grid k) :
    2/3 ≤ restricted (grid k) (row (radius k)) (node (radius k)) 0 (cap (radius k)) x := by
  obtain ⟨hx0,hx1⟩ := inside_grid k hx
  have hd := radius_pos k
  have hge (y : ℝ) (hy : -radius k ≤ y) (hz : y ≤ 1+radius k) :
      extend (grid k) (cap (radius k)) y ≤ cap (radius k) y := by
    rw [extend]
    split
    · exact le_rfl
    · exact mul_nonneg (by linarith) (by linarith)
  rw [restricted, ← cap_row hd (radius k) x]
  exact row_order hd (by simp [extend, hx])
    (hge _ (by linarith) (by linarith)) (hge _ (by linarith) (by linarith))

/-- All conditions of the scalar refinement theorem are verified at
each grid size, including a comparison barrier and the row bound. -/
def mesh (k : ℕ) : Mesh J J volume (4*h k) 1 1 1 16 5 0 2 cubic source where
  free := grid k
  active := ⟨_, center k⟩
  z := node (radius k)
  w := fun _ => weight (radius k)
  K := kernel (radius k)
  fits x _ := fit (radius_pos k) x
  stable x _ := stable (radius_pos k) x
  consistency x _ := by
    change |continuum volume (radius k) (kernel (radius k)) cubic x -
      source x| ≤ 0
    rw [continuum_cubic (radius_pos k), sub_self, abs_zero]
  positive x _ j := (row_pos (radius_pos k) x j).le
  barrier := fun x => 2 * cap (radius k) x
  strict x hx := by
    obtain ⟨hx0,hx1⟩ := inside_grid k hx
    have hd := radius_pos k
    exact mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  bounded x _ := by
    have hd := radius_pos k
    have hle := radius_le k
    nlinarith [cap_upper (radius k) x]
  barrierRow x hx := by
    rw [restricted_scale]
    exact le_trans (show (1:ℝ) ≤ 2 * (2/3) by norm_num)
      (mul_le_mul_of_nonneg_left (clipped_large k hx) (by norm_num))

def err (k : ℕ) (x : ℝ) : ℝ := (mesh k).solution x - cubic x
def peak (k : ℕ) : ℝ := (grid k).sup' ⟨_,center k⟩ fun x => |err k x|

theorem error_equation (k : ℕ) (x : ℝ) (hx : x ∈ grid k) :
    restricted (grid k) (row (radius k)) (node (radius k)) 0 (err k) x = radius k/6 := by
  have he : extend (grid k) (err k) = err k := extend_eq fun y hy =>
    sub_eq_zero.mpr ((mesh k).exterior y hy)
  have hsol : op (row (radius k)) (node (radius k)) 0 (mesh k).solution x = source x :=
    (mesh k).equation x hx
  rw [restricted, he]
  unfold err
  rw [op_sub (hasSum_fintype _).summable (hasSum_fintype _).summable,
    hsol, discrete_cubic (radius_pos k), sub_sub_cancel]

def trial (k : ℕ) (r : ℝ) (x : ℝ) : ℝ :=
  radius k/4 * extend (grid k) (cap r) x

theorem trial_equation (k : ℕ) (r x : ℝ) :
    restricted (grid k) (row (radius k)) (node (radius k)) 0 (trial k r) x =
      radius k/4 * restricted (grid k) (row (radius k)) (node (radius k)) 0 (cap r) x := by
  have he : extend (grid k) (extend (grid k) (cap r)) = extend (grid k) (cap r) :=
    extend_eq fun y hy => by simp [extend, hy]
  unfold trial
  rw [restricted_scale, restricted, he, restricted]

theorem sandwich (k : ℕ) : trial k 0 ≤ err k ∧ err k ≤ trial k (radius k) := by
  have hc := compare (s := grid k) (w := row (radius k)) (next := node (radius k))
    (q := 0) (b := (mesh k).barrier) (fun _ _ => (hasSum_fintype _).summable)
    (fun x _ j => (row_pos (radius_pos k) x j).le)
    (mesh k).strict (fun x hx => zero_lt_one.trans_le ((mesh k).barrierRow x hx))
  have he (x) (hx : x ∉ grid k) (r : ℝ) : trial k r x = err k x := by
    simp only [trial, extend, ite_eq_right hx, mul_zero, err, (mesh k).exterior x hx, sub_self]
  have hd : 0 ≤ radius k/4 := div_nonneg (radius_pos k).le (by norm_num)
  constructor
  · apply hc _ _ _ (fun x hx => (he x hx _).le)
    intro x hx
    rw [trial_equation, error_equation k x hx]
    exact (mul_le_mul_of_nonneg_left (clipped_small k hx) hd).trans_eq (by ring)
  · apply hc _ _ _ (fun x hx => (he x hx _).ge)
    intro x hx
    rw [trial_equation, error_equation k x hx]
    exact (show radius k/6 = radius k/4 * (2/3) by ring).trans_le
      (mul_le_mul_of_nonneg_left (clipped_large k hx) hd)

theorem normalized_bounds (k : ℕ) :
    1/16 ≤ peak k / radius k ∧ peak k / radius k ≤
      (1/4 + radius k + radius k^2)/4 := by
  have hd := radius_pos k
  obtain ⟨hl,hu⟩ := sandwich k
  constructor
  · rw [le_div_iff₀ hd]
    have ht := hl (1/2)
    rw [trial, extend, ite_eq_left (center k)] at ht
    refine le_trans ?_ (Finset.le_sup' (s := grid k) (fun x => |err k x|) (center k))
    refine le_trans ?_ (ht.trans (le_abs_self _))
    unfold cap
    exact le_of_eq (by ring)
  · rw [div_le_iff₀ hd]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨hx0,hx1⟩ := inside_grid k hx
    have ht := hl x
    have ht' := hu x
    rw [trial, extend, ite_eq_left hx] at ht ht'
    have hpos : 0 ≤ cap 0 x := by
      unfold cap
      exact mul_nonneg (by linarith) (by linarith)
    rw [abs_of_nonneg ((mul_nonneg (by positivity) hpos).trans ht)]
    exact (ht'.trans (mul_le_mul_of_nonneg_left (cap_upper _ _) (by positivity))).trans_eq
      (by ring)

/-- The normalized maximum error has a nonzero limit. -/
theorem normalized_limit : Tendsto (fun k => peak k / radius k) atTop (𝓝 (1/16)) := by
  have ht : Tendsto (fun k => (1/4 + radius k + radius k^2)/4) atTop (𝓝 (1/16)) := by
    convert (((radius_limit.const_add (1/4)).add (radius_limit.pow 2)).div_const 4) using 2
    norm_num
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k => (normalized_bounds k).1) (fun k => (normalized_bounds k).2)

/-- Apply the general compatibility theorem on this explicit grid. -/
theorem converges : Tendsto peak atTop (𝓝 0) :=
  (compatible (M := 4) (by norm_num) h_limit tendsto_const_nhds (by norm_num) mesh).2

#print axioms sandwich
#print axioms normalized_limit
#print axioms converges

end Applications.N5CubicMesh
