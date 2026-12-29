module
public import NonLocalLib.Kernel.BondShift
public import NonLocalLib.Kernel.SliceField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square estimates for single endpoints with the inverse-length weight
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}
variable {F : Pair d → ℝ} [SFinite μ]

def leftValue (w : Body d → ℝ) (y : Pair d) := w y.2 / Real.sqrt ‖y.1‖

omit [SFinite μ] in
theorem left_mem (hμ : Integrable (fun ξ => ‖ξ‖⁻¹) μ)
    (hw : MemLp w 2 (volume : Measure (Body d))) :
    MemLp (leftValue w) 2 (μ.prod volume) := by
  have hm : AEStronglyMeasurable (leftValue w) (μ.prod volume) :=
    ((hw.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).aemeasurable.div
      measurable_fst.norm.sqrt.aemeasurable).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  refine (hμ.mul_prod hw.integrable_sq).congr (.of_forall fun y => ?_)
  dsimp only
  rw [leftValue,div_pow,Real.sq_sqrt (norm_nonneg _),div_eq_mul_inv,mul_comm]

theorem step_mem (hF : MemLp F 2 (μ.prod volume)) (t : ℝ) :
    MemLp (fun y => F (step t y)) 2 (μ.prod volume) :=
  hF.comp_measurePreserving (step_preserves μ t)

theorem step_transfer (μ : Measure (Body d)) [SFinite μ] (A F : Pair d → ℝ) (t : ℝ) :
    (∫ y, F (step (-t) y) * A y ∂μ.prod volume) =
      ∫ y, F y * A (step t y) ∂μ.prod volume := by
  rw [← (step_preserves μ t).integral_comp' (fun y => F (step (-t) y) * A y)]
  simp [step]

#print axioms left_mem
#print axioms step_mem
#print axioms step_transfer

end NonLocalLib.Kernel.BondPassage
