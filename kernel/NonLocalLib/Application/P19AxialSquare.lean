module
public import NonLocalLib.Kernel.ScreenUpper
public import NonLocalLib.Application.P19ElasticBudget
public import NonLocalLib.Application.P19WindowData
public import NonLocalLib.Kernel.SlicedIntegralBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Integrate the longitudinal square on each perpendicular base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}

def Deformation.axialSquare (s : Deformation k U w) (e : Body d) :=
  bulkMass U fun x => ⟪s.strain x e,e⟫

def Deformation.lineSquare (s : Deformation k U w) (e : Body d) (z : Screen e) :=
  ∫⁻ t, ENNReal.ofReal (s.bulk e (NonLocalLib.Kernel.Slicing.point e z t) ^ 2)

theorem Deformation.mean_square (s : Deformation k U w) (he : ‖e‖ = 1) :
    AEMeasurable (s.lineSquare e) volume ∧
    (∫⁻ z : Screen e, s.lineSquare e z) = s.axialSquare e := by
  have h := (s.vol_int e).integrable_indicator s.domain.measurableSet
  obtain ⟨hm,hi⟩ := frame_lintegral he (h.aemeasurable.pow_const 2).ennreal_ofReal
  refine ⟨hm,hi.trans ?_⟩
  rw [axialSquare,bulkMass,← lintegral_indicator s.domain.measurableSet]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ U <;> simp [hx]

theorem Deformation.axial_meas (s : Deformation k U w) (q : Body d) :
    Measurable (fun ξ => s.axialSquare (direction q ξ)) := by
  borelize (Body d →L[ℝ] Body d)
  have hg : Continuous (fun p : Body d × (Body d →L[ℝ] Body d) => ⟪p.2 p.1,p.1⟫) := by fun_prop
  exact bulk_measurable (u := s.strain) (D := U) (e := direction q)
    (g := fun p : Body d × (Body d →L[ℝ] Body d) => ⟪p.2 p.1,p.1⟫)
    s.density.aemeasurable (direction_meas q) hg.measurable

theorem Deformation.mean_budget (s : Deformation k U w) (he : ‖e‖ = 1)
    (a β : ℝ) :
    (∫⁻ z : Screen e, ENNReal.ofReal a * s.lineSquare e z +
      ENNReal.ofReal β * encounters e s.carrier z) =
      ENNReal.ofReal a * s.axialSquare e + ENNReal.ofReal β * total e s.carrier := by
  obtain ⟨hm,hi⟩ := s.mean_square he
  have h : AEMeasurable (fun z => ENNReal.ofReal a * s.lineSquare e z) volume :=
    aemeasurable_const.mul hm
  rw [lintegral_add_left' h,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hi,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

#print axioms Deformation.mean_square
#print axioms Deformation.axial_meas
#print axioms Deformation.mean_budget

end NonLocalLib.Application.P19.IntegralGeometry
