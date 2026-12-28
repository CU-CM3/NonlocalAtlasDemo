module

public import NonLocalLib.Application.I6FifthPolarLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial integration on a compact convex horizontal base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

namespace Hub
variable (P : Hub T)

def fibre (g : Plane d → ℝ) (z : Plane d) :=
  ∫ r in Icc (0:ℝ) 1, weight d r * g (P.expand r z)

theorem fibre_eq (g : Plane d → ℝ) (z : Plane d) :
    (∫ r, g (P.expand r z) ∂law d) = P.fibre g z := by
  rw [law,integral_withDensity_eq_integral_toReal_smul (wt_cont d).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [ENNReal.toReal_ofReal (wt_nn d hx.1),smul_eq_mul]

theorem polar [NeZero d] {g : Plane d → ℝ} (hg : Continuous g) :
    Integrable (P.fibre g) P.surface ∧
      (∫ x, g x ∂baseVol T) = ∫ z, P.fibre g z ∂P.surface := by
  let f := fun q : Plane d × ℝ => g (P.expand q.2 q.1)
  have hf : Continuous f := by unfold f expand; fun_prop
  have he : f ∘ P.joint = g := funext fun x => congrArg g (P.recover x)
  have hi : Integrable f (P.surface.prod (law d)) := by
    rw [P.polar_law,integrable_map_measure hf.aestronglyMeasurable P.joint_meas.aemeasurable,he]
    exact hg.continuousOn.integrableOn_compact (compact_body T)
  have hw : P.fibre g = fun z => ∫ r, f (z,r) ∂law d :=
    funext fun z => (P.fibre_eq g z).symm
  rw [hw]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod f hi,P.polar_law,integral_map P.joint_meas.aemeasurable
    hf.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun x => (congrFun he x).symm)

theorem surface_integrable [NeZero d] {g : Plane d → ℝ} (hg : Continuous g) :
    Integrable g P.surface := by
  have hi : IntegrableOn g (body T) P.surface :=
    hg.continuousOn.integrableOn_compact (compact_body T)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem P.inside_ae] at hi

#print axioms polar

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
