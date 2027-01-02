module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectCoordinates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Continuous loads from global duality
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Direct

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Application.C10.Average
open scoped ContDiff
open Dirichlet Rotation Scale

variable {n : ℕ} {s p q : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]


def controls (n : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hs : 0 < s) (r : ℝ) :=
  ∃ B : ℝ, ∀ w : LpR n p, InP r (smoothOp n p hs w) ∧
    size r (smoothOp n p hs w) ≤ B * ‖w‖

theorem controls_self (n : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hs : 0 < s) : controls n p hs p :=
  ⟨_,fun w => ⟨Lp.memLp _,(smoothOp n p hs).le_opNorm w⟩⟩

theorem continuous_load {r : ℝ} {hs : 0 < s} (h : controls n p hs r)
    (hr : r.HolderConjugate q) (hg : InP q f) :
    ∃ L : LpR n p →L[ℝ] ℝ, ∀ u, L u = ∫ x, f x * smoothOp n p hs u x := by
  obtain ⟨B,hB⟩ := h
  let T := smoothOp n p hs
  have := hr.symm.ennrealOfReal
  have hi (u : LpR n p) : Integrable (fun x => f x * T u x) := hg.integrable_mul (hB u).1
  let L : LpR n p →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ x, f x * T u x
      map_add' := by
        intro u v
        rw [map_add,← integral_add (hi u) (hi v)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add (T u) (T v)] with x he
        rw [he,Pi.add_apply,mul_add]
      map_smul' := by
        intro c u
        rw [map_smul, RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c (T u)] with x he
        rw [he,Pi.smul_apply,smul_eq_mul,mul_left_comm] }
  have hb (u) : ‖L u‖ ≤ size q f * B * ‖u‖ := by
    rw [Real.norm_eq_abs,mul_assoc]
    exact (pair_bound hr.symm hg (hB u).1).trans
      (mul_le_mul_of_nonneg_left (hB u).2 (size_nn _ _))
  exact ⟨L.mkContinuous _ hb,fun _ => rfl⟩

end NonLocalLib.Application.C9.Direct
