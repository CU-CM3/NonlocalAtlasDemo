module

public import NonLocalLib.Application.I6FifthBasisCell
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructing a physical simplex chart from an inscribed ball and a diameter
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
open scoped Classical
variable {d : ℕ} {h C : ℝ} {K : Reference.Chart d h} {σ : Type*} {v : σ → Plane d}

namespace LinearCell

def simplexHull (v : σ → Plane d) (P : Finset σ) := convexHull ℝ (v '' (P : Set σ))

theorem hull_compact (v : σ → Plane d) (P : Finset σ) : IsCompact (simplexHull v P) :=
  (P.finite_toSet.image v).isCompact_convexHull (𝕜 := ℝ)

def chart (P : Finset σ) (hh : 0 < h) (hc : 1 ≤ C)
    (hr : ∃ z : Plane d, closedBall z (h/C) ⊆ simplexHull v P)
    (hd : diam (simplexHull v P) ≤ 2*h) : Reference.Chart d h where
  R := {
    cell := simplexHull v P
    convex := convex_convexHull ℝ _
    compact := hull_compact v P
    pos := by
      obtain ⟨z,hz⟩ := hr
      have hp := div_pos hh (zero_lt_one.trans_le hc)
      have hq := ((isOpen_ball (x := z) (ε := h/C)).measure_pos (μ := volume)
        (nonempty_ball.mpr hp))
      exact ENNReal.toReal_pos (hq.trans_le (measure_mono (ball_subset_closedBall.trans hz))).ne'
        (hull_compact v P).measure_ne_top }
  loc := id
  cont := continuous_id
  speed x hx y hy t _ := by
    refine ⟨(-(1/2:ℝ)) • (x-y),?_,?_⟩
    · exact (((hasDerivAt_id' t).div_const 2).const_sub 1).smul_const (x-y) |>.const_add y
    have hx' := (dist_le_diam_of_mem (hull_compact v P).isBounded hx hy).trans hd
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2),← dist_eq_norm]
    linarith

def ofVertices (P : Finset σ) (B : AffineBasis (↥P) ℝ (Plane d))
    (hb : ∀ j : ↥P, B j = v j) (hs : (P.card:ℝ) ≤ C) (hc : 1 ≤ C) (hh : 0 < h)
    (hr : ∃ z : Plane d, closedBall z (h/C) ⊆ simplexHull v P)
    (hd : diam (simplexHull v P) ≤ 2*h) :
    LinearCell (chart P hh hc hr hd) C v :=
  ofBasis P B hb hs hc hh hr rfl (fun _ _ => rfl)

#print axioms ofVertices

end LinearCell

end NonLocalLib.Application.I6.Graded.Fifth
