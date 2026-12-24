module

public import NonLocalLib.Application.N3EnergyFigureFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Exact finite-grid peaks in Figure 1

Every even partition attaining the fixed ratio r = 1 has
a pair of central cells. Their common value is the maximum
of the anchored solution. The three meshes shown on p. 296
are obtained by specialization, without floating arithmetic.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N3.Figure

open MeasureTheory Set Filter Topology Function
open NonLocalLib.Kernel NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.ReflectedLoad
open scoped Classical

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

variable {n i : ℕ} {h x : ℝ} {U : ℕ → ℝ}

theorem middle (m : Mesh (2*n) h) : wall h n = 1/2 := by
  have e := m.span
  push_cast at e
  unfold wall
  linarith

theorem half_pos (m : Mesh (2*n) h) : n < 2*n := by
  have hn : n ≠ 0 := by
    intro z
    have b := middle m
    simp [z,wall] at b
  omega

theorem away (m : Mesh (2*n) h) (i : ℕ) :
    h^2/4 ≤ (mid h i - 1/2)^2 := by
  rcases lt_or_ge i n with lt|le
  · have e := (wall_mono m (show i+1 ≤ n from lt)).trans (middle m).le
    rw [wall_succ] at e
    have s : mid h i - 1/2 ≤ -(h/2) := by unfold mid; linarith only [e]
    nlinarith only [s, m.pos, mul_nonneg m.pos.le (sub_nonneg.mpr s),
      sq_nonneg (mid h i - 1/2+h/2)]
  have e := (middle m).ge.trans (wall_mono m le)
  have s : h/2 ≤ mid h i - 1/2 := by unfold mid; linarith only [e]
  nlinarith only [s, m.pos, mul_nonneg m.pos.le (sub_nonneg.mpr s),
    sq_nonneg (mid h i - 1/2-h/2)]

theorem curve_bound (hx : x ∈ J) (hgap : h^2/4 ≤ (x-1/2)^2) :
    curve h x ≤ 1/24-h^2/6 := by
  have q : (x-1/2)^2 ≤ 1/4 := by
    nlinarith only [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)]
  have b : 0 ≤ 1/3 + h^2/6 - 2/3*(x-1/2)^2 := by
    linarith only [sq_nonneg h,q]
  rw [← sub_nonneg]
  have e : 1/24-h^2/6 - curve h x =
      ((x-1/2)^2-h^2/4)*(1/3 + h^2/6 - 2/3*(x-1/2)^2) := by
    unfold curve target
    ring
  rw [e]
  exact mul_nonneg (sub_nonneg.mpr hgap) b

theorem peak (m : Mesh (2*n) h) (b : Balance (2*n) h U) (start : U 0 = 0) :
    IsGreatest (U '' Iio (2*n)) (1/24 - h^2/6) := by
  constructor
  · refine ⟨n,half_pos m,?_⟩
    rw [anchored m b start n (half_pos m),height,mid,middle m,curve,target]
    ring
  rintro _ ⟨i,hi,rfl⟩
  rw [anchored m b start i hi]
  exact curve_bound (mid_mem m hi) (away m i)

-- claim: N3-figure-1@1
/-- Exact peak heights for the three grids. The heights follow
from the cell balance equations with first cell fixed at zero.
Comparison to printed plot coordinates is a separate numerical check. -/
theorem figure_peaks :
    IsGreatest (height (1/16) '' Iio 16) (21/512) ∧
    IsGreatest (height (1/32) '' Iio 32) (85/2048) ∧
    IsGreatest (height (1/1024) '' Iio 1024) (87381/2097152) := by
  have a : Mesh (2*8) (1/16) := ⟨by norm_num,by norm_num⟩
  have b : Mesh (2*16) (1/32) := ⟨by norm_num,by norm_num⟩
  have c : Mesh (2*512) (1/1024) := ⟨by norm_num,by norm_num⟩
  refine ⟨?_,?_,?_⟩
  · convert peak a (balanced a) (initial _) using 1
    norm_num
  · convert peak b (balanced b) (initial _) using 1
    norm_num
  · convert peak c (balanced c) (initial _) using 1
    norm_num

#print axioms peak
#print axioms figure_peaks

end NonLocalLib.Application.N3.Figure
