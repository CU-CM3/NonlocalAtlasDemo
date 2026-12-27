module

public import NonLocalLib.Application.P19HorizonRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero extension and the essential supremum of the displacement on the body
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open NonLocalLib.Kernel

variable {n : ℕ} {R δ A B K t : ℝ}
local notation "X" => Space n

variable {D : Set (Space n)} {u : Space n → Space n} {v : Space n → ℝ}
variable {ξ h : Space n} {J f : ℝ → ℝ}


def extension (U : Field D) : X → X := D.indicator U

def peak (U : Field D) := (eLpNorm (U : X → X) ⊤ (volume.restrict D)).toReal

theorem ext_meas (hD : MeasurableSet D) (U : Field D) : Measurable (extension U) :=
  (Lp.stronglyMeasurable U).measurable.indicator hD

theorem ext_L2 (hD : MeasurableSet D) (U : Field D) : MemLp (extension U) 2 volume :=
  (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr (Lp.memLp U)

theorem ext_zero (U : Field D) : ZeroOff D (extension U) :=
  fun _ h => indicator_of_notMem h _

theorem ext_confined (hD : D ⊆ closedBall 0 B) (U : Field D) : Confined B (extension U) :=
  fun x hx => ext_zero U x fun hm => (not_le.mpr hx) (mem_closedBall_zero_iff.mp (hD hm))

theorem ext_bound (hD : MeasurableSet D) {U : Field D}
    (hu : MemLp (U : X → X) ⊤ (volume.restrict D)) :
    ∀ᵐ x, ‖extension U x‖ ≤ peak U := by
  have h : ∀ᵐ x ∂volume.restrict D, ‖U x‖ₑ ≤ eLpNorm (U : X → X) ⊤ (volume.restrict D) := by
    rw [eLpNorm_exponent_top hu.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  filter_upwards [(ae_restrict_iff' hD).mp h] with x hx
  by_cases he : x ∈ D
  · rw [extension,indicator_of_mem he,peak]
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hu.eLpNorm_lt_top.ne (hx he)
  rw [ext_zero U x he,norm_zero]
  exact ENNReal.toReal_nonneg

theorem jump_bound (hr : ∀ᵐ x, ‖u x‖ ≤ R) (δ : ℝ) (ξ : X) :
    ∀ᵐ x, |axial δ u (ξ,x)| ≤ 2*R := by
  filter_upwards [hr,(measurePreserving_add_right volume (δ • ξ)).quasiMeasurePreserving.ae hr]
    with x hx hy
  have h₁ : |axial δ u (ξ,x)| ≤ ‖jump δ u (ξ,x)‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs]
    exact axial_le δ u ξ x
  exact h₁.trans ((norm_sub_le _ _).trans ((add_le_add hy hx).trans_eq (two_mul R).symm))

end NonLocalLib.Application.P19.Horizon
