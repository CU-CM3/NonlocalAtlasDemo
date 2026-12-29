module
public import NonLocalLib.Kernel.BulkSwap
public import NonLocalLib.Kernel.BondRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurability of a directional evaluation on a material field
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {q x ξ : Body d} {U : Set (Body d)} {φ : Body d → Body d}
    {L : Body d → ℝ} {δ : ℕ → ℝ} {μ : Measure (Body d)}
    {G : Body d → Body d →L[ℝ] Body d}
open NonLocalLib.Kernel.Slicing
variable {X : Type*} [MeasurableSpace X] {F : Body d → X} {g : Body d × X → ℝ}

theorem dir_eval (q : Body d) (hF : Measurable F) (hg : Measurable g) :
    Measurable (fun y : Pair d => g (direction q y.1,F y.2)) :=
  hg.comp (((direction_meas q).comp measurable_fst).prodMk (hF.comp measurable_snd))

theorem dir_eval_ae [SFinite μ] (q : Body d)
    (hF : AEMeasurable F (volume.restrict U)) (hg : Measurable g) :
    AEMeasurable (fun y : Pair d => g (direction q y.1,F y.2)) (μ.prod (volume.restrict U)) :=
  hg.comp_aemeasurable (((direction_meas q).comp measurable_fst).aemeasurable.prodMk
    (hF.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))

#print axioms dir_eval
#print axioms dir_eval_ae

end NonLocalLib.Kernel.BondPassage
