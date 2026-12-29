module
public import NonLocalLib.Application.P18PlanarTrace
public import NonLocalLib.Application.P18WeakAxes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Reconstruct the special scalar derivative, with its normal and trace difference
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19.IntegralGeometry
open NonLocalLib.Application.P19.BoundedDeformation
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x n : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ} {c : ℝ≥0∞}

variable {B : Basis (Fin 2) ℝ (Body 2)}

/-- Includes the relation between the measured amplitude and the actual
one-sided limits, in addition to the distributional identity. -/
def Faithful (s : Variation D (genuineJump D u) u) : Prop :=
  ∀ x ∈ genuineJump D u, ∃ p m : ℝ, p ≠ m ∧ capTrace u x (s.normal x) p ∧
    capTrace u x (-s.normal x) m ∧ s.amplitude x = p - m

-- claim: P18-t3-1@2
/-- Diagonal testing gives all components of the scalar weak gradient.
No hypothesis on a pre-existing surface or on absence of diffuse singular
mass is used. -/
theorem scalar_from_axes (ho : IsOpen D) (hi : IntegrableOn u D)
    (hs : BasisData D (fun x => duplicate (u x)) B) :
    ∃ s : Variation D (genuineJump D u) u, Faithful s := by
  obtain ⟨R,H,hj,hn,hb⟩ := planar_trace ho hi hs
  have hR := H.cover
  rw [hn,hj] at hR
  have hfin : IntegrableOn (fun x => R.pos x - R.neg x)
      (genuineJump D u) (surface 1 (Body 2)) := by
    have ha := Integrable.inner_const (𝕜 := ℝ) H.finite (axes 2 0)
    rw [hj,hb] at ha
    simpa only [IntegrableOn,inner_sub_left,duplicate_axis] using ha
  have hg := diagonal_grad_int H.strain H.density
  refine ⟨⟨ho,hi,_,hg,R.N,_,fun _ hx => hx.1,hR,R.plus.sub R.minus,
    fun y hy => sub_ne_zero.mpr (R.data y hy).2.1,hfin,?_⟩,?_⟩
  · intro e _ φ hc hk he
    refine weak_axes hi hg hR hfin hc hk ?_ e
    intro i
    have ht := H.weak (axes 2 i) ((axes 2).norm_eq_one i) φ hc hk he
    rw [hj,hn,hb] at ht
    simpa only [inner_sub_left,duplicate_axis,diagonal_grad_axis] using ht
  · intro y hy
    obtain ⟨_,h1,h2,h3⟩ := R.data y hy
    exact ⟨_,_,h1,h2,h3,rfl⟩

#print axioms scalar_from_axes

end NonLocalLib.Application.P18.ScalarSections
