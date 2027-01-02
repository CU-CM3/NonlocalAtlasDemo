module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G7FluxReflection
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · The weighted p-flux and its coordinate divergence
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Flux

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.PowerFlux
open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7ConsistencyEvent NonLocalLib.Application.G7Radial

variable {d : ℕ} {Φ : ℝ → ℝ} {B p : ℝ}

def gradient (u : Vec d → ℝ) (x : Vec d) := (InnerProductSpace.toDual ℝ (Vec d)).symm (D u x)

theorem linear_eval (u : Vec d → ℝ) (x z : Vec d) :
    ⟪gradient u x,z⟫ = D u x z := InnerProductSpace.toDual_symm_apply

theorem coordinate (u : Vec d → ℝ) (x : Vec d) (i : Fin d) :
    gradient u x i = D u x (e i) := by
  rw [← basis i,real_inner_comm,linear_eval]

def flux (p : ℝ) (f u : Vec d → ℝ) (i : Fin d) (x : Vec d) :=
  f x^2 * (‖gradient u x‖^(p-2) * gradient u x i)

def divergence (p : ℝ) (f u : Vec d → ℝ) :=
  ∑ i, deriv (fun t : ℝ => flux p f u i (t • e i)) 0

def field (p : ℝ) (f u : Vec d → ℝ) (i : Fin d) (x z : Vec d) :=
  f x^2 * (psi p (D u x z)*z i)

theorem field_value (hp : 3 ≤ p) (R : Radial Φ B) (o : Fin d) (f u : Vec d → ℝ)
    (i : Fin d) (x : Vec d) :
    (∫ z, field p f u i x z ∂κ d Φ) = constant Φ p o * flux p f u i x := by
  unfold field flux
  simp_rw [← linear_eval]
  rw [integral_const_mul,averaged_flux hp R o]
  ring

end NonLocalLib.Application.G7.Flux
