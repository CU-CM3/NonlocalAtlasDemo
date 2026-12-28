module

public import NonLocalLib.Application.I6FifthJoin
public import NonLocalLib.Application.I6FifthEnergy
public import NonLocalLib.Application.I6FifthWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordinary H¹ functions and bounded approximation of pointwise maxima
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
variable {τ : Measure (Plane d)}
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Isometric realization of ordinary H¹ by a dense family of restrictions
of C¹ functions. The boundary measure is carried by the frontier, and the
bounded trace agrees with restriction there. No order structure on H¹
or commutation of traces with nonlinear operations is required. -/
structure Ordinary (T : Board d h C N ι σ) (τ : Measure (Plane d))
    (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] where
  val : G →L[ℝ] Lp ℝ 2 (baseVol T)
  grad : G →L[ℝ] Lp (Plane d) 2 (baseVol T)
  trace : G →L[ℝ] Lp ℝ 2 τ
  boundary : ∀ᵐ x ∂τ, x ∈ frontier (body T)
  injective : Function.Injective val
  norm_sq : ∀ u, ‖u‖^2 = ‖val u‖^2 + ‖grad u‖^2
  smooth : First d → G
  value_smooth : ∀ f, val (smooth f) = readField T f.cont
  grad_smooth : ∀ f, grad (smooth f) = readField T f.cgrad
  trace_smooth : ∀ f, ∀ᵐ x ∂τ, trace (smooth f) x = f.u x
  dense₂ : DenseRange (fun f : Field d => smooth (First.lift f))

namespace Ordinary
variable (O : Ordinary T τ G)

theorem dense : DenseRange O.smooth := by
  intro u
  apply closure_mono _ (O.dense₂ u)
  rintro _ ⟨f,rfl⟩
  exact ⟨First.lift f,rfl⟩

theorem smooth_sq (f : First d) :
    ‖O.smooth f‖^2 = (∫ x in body T, ‖f.u x‖^2) + ∫ x in body T, ‖f.grad x‖^2 := by
  rw [O.norm_sq,O.value_smooth,O.grad_smooth,read_sq,read_sq]

theorem bounded (f g : First d) {ε : ℝ} (he : 0 < ε) :
    ‖O.smooth (f.join g he)‖^2 ≤ ‖O.smooth f‖^2 + ‖O.smooth g‖^2 := by
  rw [O.smooth_sq,O.smooth_sq,O.smooth_sq,add_add_add_comm
    (∫ x in body T, ‖f.u x‖^2)]
  have hi {E : Type} [NormedAddCommGroup E] {k : Plane d → E} (hc : Continuous k) :
      Integrable (fun x => ‖k x‖^2) (volume.restrict (body T)) :=
    (hc.norm.pow 2).continuousOn.integrableOn_compact (compact_body T)
  apply add_le_add
  · rw [← integral_add (hi f.cont) (hi g.cont)]
    exact integral_mono (hi (f.join g he).cont) ((hi f.cont).add (hi g.cont))
      (fun x => larger_square he (f.u x) (g.u x))
  rw [← integral_add (hi f.cgrad) (hi g.cgrad)]
  exact integral_mono (hi (f.join g he).cgrad) ((hi f.cgrad).add (hi g.cgrad))
    (fun x => blend_square (tilt_bounds he (f.u x) (g.u x)) (f.grad x) (g.grad x))

#print axioms bounded

end Ordinary

end NonLocalLib.Application.I6.Graded.Fifth
