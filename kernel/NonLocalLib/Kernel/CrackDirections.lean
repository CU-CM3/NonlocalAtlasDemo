module

public import NonLocalLib.Kernel.CrackGauge
public import NonLocalLib.Kernel.CrackExterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A mean bound on the active directions, with no missing exterior term -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


theorem active_finite : volume (active d J c) ≠ ∞ :=
  (measure_mono active_near).trans_lt measure_ball_lt_top |>.ne

theorem active_integral (hj : Measurable J) (c : ℝ) (g : Body d → ℝ) :
    (∫ ξ in active d J c, g (-ξ)) = ∫ ξ in active d J c, g ξ := by
  rw [← integral_indicator (active_meas hj c),← integral_indicator (active_meas hj c),
    ← integral_neg_eq_self ((active d J c).indicator g) volume]
  exact integral_congr_ae (.of_forall fun ξ => by simp [Set.indicator,active])

theorem incoming (hw : Field U w M) (hj : Measurable J) :
    (∫ ξ in active d J c, variation w (ε • ξ)) ≤
      2 * ∫ ξ in active d J c, internal U w (ε • ξ) := by
  have h := hw.internal_int (active_finite (d := d) (J := J) (c := c))
    ((measurable_const (a := ε)).smul measurable_id)
  have hg : Measurable (fun ξ : Body d => ε • (-ξ)) := by fun_prop
  have h' := hw.internal_int (active_finite (d := d) (J := J) (c := c)) hg
  rw [two_mul]
  apply (integral_mono (hw.var_int active_finite ((measurable_const (a := ε)).smul measurable_id)) (h.add h')
    (fun ξ => by simpa [Pi.add_apply] using hw.reverse (ε • ξ))).trans_eq
  exact (integral_add h h').trans (congrArg (fun t : ℝ => (∫ ξ in active d J c,
    internal U w (ε • ξ)) + t) (active_integral hj c (fun ξ => internal U w (ε • ξ))))

#print axioms active_finite
#print axioms active_integral
#print axioms incoming
end NonLocalLib.Kernel.FractureScale
