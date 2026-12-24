module

public import NonLocalLib.Application.N18Split
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial convergence for a fixed regularity exponent. The coefficient
keeps its dependence on the positive gap and on the cutoff height. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NonLocalLib.Kernel.Resolvent

namespace NonLocalLib.Application.N18Bounds.Spatial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T U P : E →L[ℝ] E} {f : E} {R : First T U P f} {S : Second T U P f}
  {h α β η F C : ℝ}

def coefficient (h α β η C : ℝ) :=
  C + (constant β)⁻¹ * (1/β + C*factor h α β η + C/(2-2*β))

-- claim: N18-t4-3@2
/-- Theorem 4.3, equations (49)–(56), at the level of an abstract
elliptic approximation satisfying the estimates in Comparison.
R and S are solution operators for the two shifts, with a projected
left inverse on the discrete side. Take η = δ in the regularity range
of Lemma 4.5 or η = 0 when β > α. The error constant for positive
gap depends explicitly on the gap. -/
theorem spatial_error (D : Comparison R S h α η F C)
    (hh : 0 < h) (hs : h ≤ 1) (ha : 0 < α) (hb : β ∈ Ioo (0:ℝ) 1)
    (hc : 0 ≤ C) (hf : 0 ≤ F) (hg : 0 ≤ β-α+η)
    (u v : E) (mem : P v = v)
    (projection : ‖u-P u‖ ≤ C * scale h α * F)
    (int : IntervalIntegrable (weighted β R.difference) volume 0 1)
    (_int' : IntervalIntegrable (weighted (1-β) S.difference) volume 0 1)
    (formula : P (u-v) = (constant β)⁻¹ •
      (part β R.difference + part (1-β) S.difference)) :
    ‖u-v‖ ≤ coefficient h α β η C * h^(2*α) * F := by
  have cc := constant_pos hb
  have hn : 0 ≤ C * scale h α * F := by unfold scale; positivity
  have ba := (D.left hh hc ha hb.1 hs int).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (gap hh ha hb.1 hs hg) hn))
  have bb := D.right hh hc hb.2
  have eq : u-v = (u-P u) + P (u-v) := by rw [map_sub,mem]; abel
  rw [eq,formula]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr cc)]
  have mix := (norm_add_le _ _).trans (add_le_add ba bb)
  refine (add_le_add projection (mul_le_mul_of_nonneg_left mix
    (inv_pos.mpr cc).le)).trans_eq ?_
  unfold scale coefficient
  ring

#print axioms spatial_error
end NonLocalLib.Application.N18Bounds.Spatial
