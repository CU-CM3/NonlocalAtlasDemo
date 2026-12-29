module
public import NonLocalLib.Application.P19BulkTotal
public import NonLocalLib.Application.P19FaceTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Assemble the SBD structure once the ambient traces have been identified
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}
variable {T : TraceCarrier k U w}

theorem Matches.weak (hm : Matches T B) (hd : d = k+1) (ho : IsOpen U)
    (hs : BasisData U w B) (h : BD U w) (hj : Carries U w B T.set)
    (e : Body d) (hφ : TestOn U φ) :
    -(∫ x in U, ⟪w x,e⟫ * fderiv ℝ φ x e) =
      (∫ x in U, ⟪strainFrom h T.set x e,e⟫ * φ x) +
      ∫ x in T.set, ⟪T.jump x,e⟫ * ⟪T.normal x,e⟫ * φ x ∂surface k (Body d) := by
  have hc : Concentrated h T.set := basis_concentration ho h.1 hs hj
  have hw := (h.acts e e).split T.charts.borel (strain_product h T.set e e)
    (pair_integrable (hm.finite hd hs) e e) (hc.strain_measure ho T.charts.borel e e)
      (hm.face_measure hd hs h ho e) hφ
  have hv : (∫ x, ⟪strainFrom h T.set x e,e⟫ * φ x) =
      ∫ x in U, ⟪strainFrom h T.set x e,e⟫ * φ x := by
    rw [← integral_indicator ho.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
    have hz : φ x = 0 := by_contra fun hh => hx (hφ.inside (subset_tsupport _ hh))
    rw [indicator_of_notMem hx,hz,mul_zero]
  rw [component,work,hv,crackMass] at hw
  linarith

/-- The weak equation, the integrable bulk strain and the jump budget
are outputs, not input assumptions. Only the two geometric links to
the actual ambient traces are required beyond the section data. -/
def assembled (hd : d = k+1) (ho : IsOpen U) (hi : IntegrableOn w U)
    (hs : BasisData U w B) (T : TraceCarrier k U w)
    (hj : Carries U w B T.set) (hm : Matches T B) : Deformation k U w where
  domain := ho
  integrable := hi
  strain := strainFrom (bd_of_basis ho hi B hs) T.set
  density := (strain_integrable _ _).integrableOn
  carrier := T.set
  normal := T.normal
  jump := T.jump
  inside := T.inside
  cover := T.charts
  represents := T.represents
  measurable := T.measurable
  traces := T.traces
  finite := hm.finite hd hs
  weak := fun e _ _ h₁ h₂ h₃ => hm.weak hd ho hs (bd_of_basis ho hi B hs)
    hj e ⟨h₁,h₂,h₃⟩

theorem sbd_of_traces (hd : d = k+1) (ho : IsOpen U) (hi : IntegrableOn w U)
    (hs : BasisData U w B) (T : TraceCarrier k U w)
    (hj : Carries U w B T.set) (hm : Matches T B) : SBD k U w :=
  ⟨assembled hd ho hi hs T hj hm⟩

#print axioms Matches.weak
#print axioms sbd_of_traces

end NonLocalLib.Application.P19.BoundedDeformation
