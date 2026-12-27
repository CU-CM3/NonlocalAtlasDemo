module

public import NonLocalLib.Application.F5ChartSpacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the rotation error without choosing signs of normals
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Chart
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale Passage
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {N k : ℕ} {v : ℕ → Space n}

def Tracks (E : Set X) (v : ℕ → X) (α : ℝ) :=
  ∀ i, slab E (v i) (radius i) (width α i)

def Crossing (E : Set X) (v : ℕ → X) (α : ℝ) (N : ℕ) :=
  ∀ i, N ≤ i → amplitude α i < 1/8 ∧
    CrossesCaps (((2:ℝ)^i) • E) (v i) 1 (amplitude α i)

theorem chord_step (ha : 0 < α) (hv : Tracks E v α)
    (hc : Crossing E v α N) (hi : N ≤ i) (x : X) :
    |⟪v (i+1),x⟫| ≤ |⟪v i,x⟫| + cost α * (amplitude α i - amplitude α (i+1)) * ‖x‖ := by
  rw [amp_drop ha]
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨hw,hc'⟩ := hc i hi
  have eq : (2:ℝ) * (1/2) = 1 := by norm_num
  have hh := consecutive (at_half (hv (i+1))) (by rw [eq]; exact at_unit (hv i) :
    slab (((2:ℝ)^i) • E) (v i) (2*(1/2)) (amplitude α i))
    (by rw [eq]; exact hc') (by norm_num) (by linarith) (norm_pos_iff.mpr hx) le_rfl
  refine hh.trans (add_le_add le_rfl ?_)
  nlinarith only [mul_le_mul_of_nonneg_right (amp_anti ha (Nat.le_succ i)) (norm_nonneg x),
    mul_nonneg (amp_pos α i).le (norm_nonneg x)]

theorem chord_bound (ha : 0 < α) (hv : Tracks E v α)
    (hc : Crossing E v α N) (hi : N ≤ i) (hj : i ≤ j) (x : X) :
    |⟪v j,x⟫| ≤ |⟪v i,x⟫| + cost α * (amplitude α i - amplitude α j) * ‖x‖ := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    refine (chord_step ha hv hc (hi.trans hj) x).trans ?_
    linarith only [ih]

theorem limiting_normal (ha : 0 < α) (hv : Tracks E v α)
    (hc : Crossing E v α N) :
    ∃ w : X, ‖w‖ = 1 ∧ ∀ i, N ≤ i → ∀ x : X,
      |⟪w,x⟫| ≤ |⟪v i,x⟫| + cost α * amplitude α i * ‖x‖ := by
  obtain ⟨w,hw,φ,hφ,hlim⟩ := (isCompact_sphere (0:X) 1).tendsto_subseq
    (show ∀ i, v i ∈ sphere (0:X) 1 from fun i => by simpa using (hv i).1)
  refine ⟨w,by simpa using hw,fun i hi x => ?_⟩
  apply le_of_tendsto (hlim.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=x))).abs
  filter_upwards [hφ.tendsto_atTop (eventually_ge_atTop i)] with j hj
  refine (chord_bound ha hv hc hi hj x).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_self _ (amp_pos α _).le) (cost_pos ha).le) (norm_nonneg _)

end NonLocalLib.Application.F5.Chart
