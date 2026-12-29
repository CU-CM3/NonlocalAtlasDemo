module
public import NonLocalLib.Application.P18InitialChord
public import NonLocalLib.Application.P18ScreenBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Initial upper estimate for a single direction, counting also the bonds leaving the convex body
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

variable {E : Body 2 → Body 2} {r : Body 2 → ℝ} {i : Body 2}

def planeBound (s : Variation U J u) (a β K : ℝ) :=
  ENNReal.ofReal a * gradientMass U s.grad + ENNReal.ofReal β * surface 1 (Body 2) J +
    ENNReal.ofReal β * volume (ball (0:Body 2) (K+2))

theorem plane_bound_finite (s : Variation U J u)
    (hg : gradientMass U s.grad < ∞) (hj : surface 1 (Body 2) J < ∞) :
    planeBound s a β K < ∞ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hj⟩,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top⟩

theorem boundary_sum (s : Variation U J u)
    (hg : gradientMass U s.grad < ∞) (hj : surface 1 (Body 2) J < ∞)
    (H : Potential f a β) (ht : ∀ t ≥ 0, f t ≤ a*t)
    (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hv : Convex ℝ U) (hb : ∀ x ∈ U, ‖x‖ ≤ K)
    (he : Measurable E) (h : ∀ j, ‖E j‖ = 1)
    (hr : Measurable r) (hp : ∀ j, 0 < r j) (hu : Measurable u) (i : Body 2) :
    (∫⁻ x in U, (transverse 2).bond E r f u (i,x)) ≤ planeBound s a β K := by
  have hd : finrank ℝ (Body 2) = 1+1 := by simp [Body]
  have hi := h i
  obtain ⟨_,hs⟩ := integrate_section hi s.domain ((transverse 2).meas_bond H he hr hu)
  obtain ⟨hm,hx⟩ := integrate_exit hi K β
  obtain ⟨hdens,hc⟩ := line_bulk s hi
  have hc' := s.cover.count_bound hd hi
  let G := fun z : Screen (E i) =>
    ∫⁻ t, ENNReal.ofReal (bulkLine s (E i) (NonLocalLib.Kernel.Slicing.point (E i) z t) ^ 2)
  rw [← hs,planeBound,← hx]
  refine le_trans (b := ∫⁻ z : Screen (E i), ENNReal.ofReal a * G z +
    ENNReal.ofReal β * encounters (E i) J z + exitCost β K E (through E i z)) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [line_finite s hi hg hj ha hβ] with z hz
    have hb' := section_upper (transverse 2) H ht s.domain hv hb h hp hu (through E i z) hz.1
    exact hb'.trans (add_le_add hz.2 le_rfl)
  have hG : AEMeasurable (fun z => ENNReal.ofReal a * G z) volume := aemeasurable_const.mul hdens
  rw [lintegral_add_right' _ hm,lintegral_add_left' hG,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact add_le_add (add_le_add (mul_le_mul_right hc _) (mul_le_mul_right hc' _)) le_rfl

#print axioms plane_bound_finite
#print axioms boundary_sum

end NonLocalLib.Application.P18.ScalarSections
