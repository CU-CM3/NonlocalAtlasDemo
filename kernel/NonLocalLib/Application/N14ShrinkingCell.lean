module

public import NonLocalLib.Application.N14InfiniteRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N14 · Both samples of a shrinking cell

There is no assumption of a mesh-uniform quadrature error. At each fixed
positive distance from the singularity the two coefficients tend to their
different leading masses. The jump at distance two can be discarded for
the Lebesgue integral.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N14.Quadrature

open Real Set Filter Topology

def cell (h y : ℝ) : ℕ := ⌊y/(2*h)⌋₊

theorem cell_mem {h y : ℝ} (hh : 0 < h) (hy : 0 ≤ y) (k : ℕ) :
    cell h y = k ↔ y ∈ Ico ((k:ℝ)*(2*h)) (((k:ℝ)+1)*(2*h)) := by
  unfold cell
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity), mem_Ico]

theorem cell_tendsto {y : ℝ} (hy : 0 < y) :
    Tendsto (fun h : ℝ => cell h y) (𝓝[>] 0) atTop := by
  apply tendsto_nat_floor_atTop.comp
  apply tendsto_atTop.2
  intro b
  have ht : Tendsto (fun h : ℝ => b * (2*h)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).const_mul 2).const_mul b
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hy)] with h hh hlt
  exact (le_div_iff₀ (mul_pos (by norm_num) (show 0 < h from hh))).mpr hlt.le

theorem loc_bounds {h y : ℝ} (hh : 0 < h) (hy : 0 ≤ y) (b : Bool) :
    y - 2*h ≤ loc h (cell h y) b ∧ loc h (cell h y) b ≤ y + 2*h := by
  have hm := (cell_mem hh hy (cell h y)).mp rfl
  rcases hm with ⟨lo,hi⟩
  cases b <;> simp only [loc, index, Bool.false_eq_true, ↓reduceIte, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] <;> constructor <;> nlinarith

theorem loc_limit {y : ℝ} (hy : 0 ≤ y) (b : Bool) :
    Tendsto (fun h : ℝ => loc h (cell h y) b) (𝓝[>] 0) (𝓝 y) := by
  have ht : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).const_mul 2)
  have low : Tendsto (fun h : ℝ => y-2*h) (𝓝[>] 0) (𝓝 y) := by
    simpa using ht.const_sub y
  have high : Tendsto (fun h : ℝ => y+2*h) (𝓝[>] 0) (𝓝 y) := by
    simpa using ht.const_add y
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono fun _ hh => (loc_bounds hh hy b).1)
    ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono fun _ hh => (loc_bounds hh hy b).2)

def value (q : Bool) (a h : ℝ) (k : ℕ) (b : Bool) :=
  sample q a h k b * wall (loc h k b)

theorem value_limit (q b : Bool) (a : ℝ) {y : ℝ} (hy : 0 < y) (hn : y ≠ 2) :
    Tendsto (fun h => value q a h (cell h y) b) (𝓝[>] 0) (𝓝 (density a y * mass q b)) := by
  have l := loc_limit hy.le b
  have he := (Real.continuousAt_rpow_const y (-(1+a)) (Or.inl hy.ne')).tendsto.comp l
  have h := (he.mul ((coeff_limit q b a).comp (cell_tendsto hy))).mul
    ((wall_cont hn).tendsto.comp l)
  rw [density_eq a hy, mul_right_comm _ (wall y) _]
  exact h

def height (q : Bool) (a h : ℝ) (k : ℕ) :=
  factor a * (value q a h k true + value q a h k false)/2

theorem height_limit (q : Bool) (a : ℝ) {y : ℝ} (hy : 0 < y) (hn : y ≠ 2) :
    Tendsto (fun h => height q a h (cell h y)) (𝓝[>] 0) (𝓝 (factor a * density a y)) := by
  have ht := (((value_limit q true a hy hn).add (value_limit q false a hy hn)).const_mul
    (factor a)).div_const 2
  rw [← mul_add, show mass q true + mass q false = 2 from sum_mass q] at ht
  rw [show factor a * (density a y * 2) / 2 = factor a * density a y by ring] at ht
  exact ht

theorem value_sum (q b : Bool) {a h : ℝ} (ha : 0 < a) (hb : a < 2) (hh : 0 < h) :
    Summable (fun k => value q a h k b) := by
  refine Summable.of_nonneg_of_le (fun k =>
    mul_nonneg (sample_nonneg q ha hb hh k b) (wall_nonneg _)) ?_ ((sample_sum q b ha hb hh).mul_right 6)
  intro k
  exact mul_le_mul_of_nonneg_left (wall_le _) (sample_nonneg q ha hb hh k b)

theorem height_nonneg (q : Bool) {a h : ℝ} (ha : 0 < a) (hb : a < 2) (hh : 0 < h) (k : ℕ) :
    0 ≤ height q a h k := by
  have p (b) : 0 ≤ value q a h k b :=
    mul_nonneg (sample_nonneg q ha hb hh _ _) (wall_nonneg _)
  exact div_nonneg (mul_nonneg (factor_pos ha hb).le (add_nonneg (p _) (p _))) (by norm_num)

theorem height_sum (q : Bool) {a h : ℝ} (ha : 0 < a) (hb : a < 2) (hh : 0 < h) :
    Summable (height q a h) :=
  (((value_sum q true ha hb hh).add (value_sum q false ha hb hh)).mul_left (factor a)).div_const 2

end NonLocalLib.Application.N14.Quadrature
