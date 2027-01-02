module

public import NonLocalLib.Application.P2SimpleLaw
public import NonLocalLib.Kernel.InvolutionEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 — an explicit elastic law sensitive to the angle between opposite bonds

This example is constructed for the state framework of (39)–(40).
It is distinct from the paper's fluid and linear solid. Opposite
reference bonds are paired by a measure-preserving involution. The law
uses the full L² state and does not evaluate a fixed pair of labels
inside an equivalence class.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Constitutive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy

variable {δ M k α : ℝ} {w : ℝ → ℝ} {Y Z : Vec3 → Vec3}

def pairing (δ : ℝ) : State δ →ₗᵢ[ℝ] State δ :=
  InvolutionEnergy.exchange (Solid.rotate_measure δ (LinearIsometryEquiv.neg ℝ))

theorem pairing_twice (δ : ℝ) : Function.Involutive (pairing δ) :=
  InvolutionEnergy.twice _ (fun x => neg_neg x)

def bend (δ : ℝ) := InvolutionEnergy.energy (pairing δ)
def couple (δ : ℝ) := InvolutionEnergy.response (pairing δ)

def bending (δ : ℝ) (Y : Vec3 → Vec3) := (∫ x, ‖Y x + Y (-x)‖^2 ∂bonds δ) / 4
def paired (Y : Vec3 → Vec3) (x : Vec3) := Y x + Y (-x)

theorem coupled_bound (U : State δ) : ‖couple δ U‖ ≤ 2 * ‖U‖ :=
  InvolutionEnergy.bound _ _

theorem coupled_derivative (U : State δ) :
    HasFDerivAt (bend δ) (innerSL ℝ (couple δ U)) U :=
  InvolutionEnergy.gradient _ (pairing_twice δ) _

theorem coupled_ae {U : State δ} (hu : U =ᵐ[bonds δ] Y) :
    couple δ U =ᵐ[bonds δ] paired Y := by
  have hm := Solid.rotate_measure δ (LinearIsometryEquiv.neg ℝ)
  have he : ∀ᵐ x ∂bonds δ, U (-x) = Y (-x) := hm.quasiMeasurePreserving.ae hu
  apply (InvolutionEnergy.paired_ae hm U).trans
  filter_upwards [hu,he] with x hx hy
  exact congrArg₂ (· + ·) hx hy

theorem paired_frame (Y : Vec3 → Vec3) (Q : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    bending δ (Q ∘ Y) = bending δ Y ∧ paired (Q ∘ Y) = Q ∘ paired Y := by
  constructor
  · simp only [bending,Function.comp_apply,← map_add,Q.norm_map]
  funext x
  simp [paired]

-- claim: P2-result-1@2
/-- An added energy-based example for (39)–(40) with bounded force
values and tagged integrals on continuous configurations. -/
theorem opposite_law (δ : ℝ) (hy : Continuous Y) :
    Realizes δ (bend δ) (couple δ) Y (bending δ Y) (paired Y) := by
  refine realize hy (hy.add (hy.comp continuous_neg)) (fun U hu => ?_)
  have he := coupled_ae hu
  refine ⟨?_,he,coupled_derivative U⟩
  change ‖couple δ U‖^2 / 4 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,bending]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [real_inner_self_eq_norm_sq,hx,paired]

#print axioms coupled_derivative
#print axioms paired_frame
#print axioms opposite_law

end NonLocalLib.Application.P2.Constitutive
