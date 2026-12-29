module
public import NonLocalLib.Application.P19Deformation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Contracting the weak symmetric gradient with a rank-one test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {k : ℕ} {D B J : Set E} {b : E → E}

variable {u : E → E}

theorem Deformation.jump_integrable (h : Deformation k D u) (he : ‖e‖ = 1) :
    IntegrableOn (fun x => ⟪h.jump x,e⟫ * ⟪h.normal x,e⟫) h.carrier (surface k E) := by
  have hi : Integrable (fun x => ⟪h.jump x,e⟫)
      ((surface k E).restrict h.carrier) := Integrable.inner_const h.finite e
  refine hi.mul_bdd (dot_measurable h.cover.normal e).aestronglyMeasurable (c:=1) ?_
  filter_upwards [h.unit] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hx,he,one_mul])

theorem masked (hD : IsOpen D) (f g : E → ℝ) :
    (∫ x, D.indicator f x * g x) = ∫ x in D, f x * g x := by
  rw [← integral_indicator hD.measurableSet]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    by_cases hx : x ∈ D <;> simp [indicator,hx])

def reading (D : Set E) (u : E → E) (e : E) := D.indicator (fun x => ⟪u x,e⟫)

def Deformation.bulk (h : Deformation k D u) (e : E) :=
  D.indicator (fun x => ⟪h.strain x e,e⟫)

def Deformation.surfaceReading (h : Deformation k D u) (e : E) :=
  orientedValue h.normal e (fun x => ⟪h.jump x,e⟫)

theorem Deformation.project (h : Deformation k D u) (he : ‖e‖ = 1) :
    Directional k D h.carrier h.normal e (reading D u e) (h.bulk e) (h.surfaceReading e) := by
  have hu : IntegrableOn (fun x => ⟪u x,e⟫) D := Integrable.inner_const h.integrable e
  have hf : IntegrableOn (fun x => ⟪h.strain x e,e⟫) D :=
    (Integrable.apply_continuousLinearMap h.density e).inner_const e
  refine ⟨h.domain,h.cover,h.inside,hu.integrable_indicator h.domain.measurableSet,
    hf.integrable_indicator h.domain.measurableSet,
    sign_measurable h.cover.normal _ (dot_measurable h.measurable _),
    sign_integrable h.cover.normal (h.jump_integrable he),?_⟩
  intro φ hp hc hs
  rw [reading,bulk,surfaceReading,masked h.domain _ (fun x => fderiv ℝ φ x e),masked h.domain _ φ,
    sign_test h.cover.normal]
  exact h.weak e he φ hp hc hs

#print axioms Deformation.jump_integrable
#print axioms masked
#print axioms Deformation.project

end NonLocalLib.Application.P19.IntegralGeometry
