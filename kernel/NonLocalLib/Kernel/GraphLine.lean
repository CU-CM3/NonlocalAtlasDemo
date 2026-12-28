module

public import NonLocalLib.Kernel.GraphJumps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Straight segments of the completed graph

The origin has a singleton fiber. At positive times, interpolate
between the left limit and the current value. A common interpolation
fraction preserves uniform endpoint bounds in any normed space.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {p q r v u : ℝ}

def before (x : ℝ → E) (t : ℝ) := if 0 < t then leftLim x t else x t

def line (a b : E) (r : ℝ) := (1-r) • a + r • b

def node (x : ℝ → E) (t r : ℝ) := line (before x t) (x t) r

theorem const_line (a : E) (r : ℝ) : line a a r = a := by
  rw [line,← add_smul,sub_add_cancel,one_smul]

theorem line_dist {x₁ x₂ y₁ y₂ : E} (hr : r ∈ Icc (0:ℝ) 1)
    (hx : dist x₁ x₂ ≤ ε) (hy : dist y₁ y₂ ≤ ε) :
    dist (line x₁ y₁ r) (line x₂ y₂ r) ≤ ε := by
  rw [line,line,dist_eq_norm,add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg hr.1]
  rw [dist_eq_norm] at hx hy
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left hy hr.1)).trans_eq (by ring)

theorem left_node (hx : IsCadlag x) (hu : 0 < u) (he : 0 < ε) :
    ∀ᶠ v in 𝓝[<] u, ∀ r ∈ Icc (0:ℝ) 1, dist (node x v r) (before x u) < ε := by
  filter_upwards [Ioo_mem_nhdsLT hu,Metric.tendsto_nhds.mp (from_left hx u) _ (half_pos he),
    Metric.tendsto_nhds.mp (hx.tendsto_nhdsLT_leftLim u) _ (half_pos he)] with v hv h₁ h₂
  intro r hr
  have h := line_dist hr h₁.le h₂.le
  rw [const_line] at h
  simp only [node,before,hv.1,hu,↓reduceIte]
  exact h.trans_lt (half_lt_self he)

theorem right_node (hx : IsCadlag x) (hu : 0 ≤ u) (he : 0 < ε) :
    ∀ᶠ v in 𝓝[>] u, ∀ r ∈ Icc (0:ℝ) 1, dist (node x v r) (x u) < ε := by
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp (from_right hx u) _ (half_pos he),
    Metric.tendsto_nhds.mp (hx.isRightContinuous u).tendsto _ (half_pos he)] with v hv h₁ h₂
  intro r hr
  have h := line_dist hr h₁.le h₂.le
  rw [const_line] at h
  rw [node,before,ite_eq_left (hu.trans_lt hv)]
  exact h.trans_lt (half_lt_self he)

#print axioms line_dist
#print axioms left_node
#print axioms right_node

end NonLocalLib.Kernel.Skorokhod
