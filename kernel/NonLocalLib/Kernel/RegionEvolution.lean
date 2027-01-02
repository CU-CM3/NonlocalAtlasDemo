module

public import NonLocalLib.Kernel.RegionDual
public import NonLocalLib.Kernel.PhaseBalance
public import NonLocalLib.Kernel.PhaseBondLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Driven viscous evolution on a bounded region

The phase and its time derivative take values in spatial L². Only the
chemical potential and the tests carry H¹ gradients. The external load
is a separate input. The smooth perturbation is written as its induced
map on L².
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

variable (D : Region d)

structure Run (D : Region d) where
  u : ℝ → Field D
  v : ℝ → Field D
  m : ℝ → Field D
  p : ℝ → Vector D
  q : ℝ → Field D
  b : ℝ → Field D
  g : ℝ → Field D

def Run.curve (a : Run D) : Curve (vol D) (Vector D) := ⟨a.u,a.m,a.q,fun _ => 0,a.p⟩

open ViscousPhase

structure Driven (K : Ambient d → Ambient d → ℝ) (γ : ℝ → ℝ → Prop)
    (P : Field D → Field D) (τ T : ℝ) (a : Run D) : Prop where
  regular : AbsolutelyContinuousOnInterval a.u 0 T
  time_derivative : ∀ᵐ t ∂time T, HasDerivAt a.u (a.v t) t
  state : MemLp a.u 2 (time T)
  velocity : MemLp a.v 2 (time T)
  potential : MemLp a.m 2 (time T)
  flux : MemLp a.p 2 (time T)
  graph : MemLp a.q 2 (time T)
  bond : MemLp a.b 2 (time T)
  load : MemLp a.g 2 (time T)
  balance : Tested (grad D) T (Run.curve D a)
  law : ∀ᵐ t ∂time T, (grad D).test (a.m t) (a.p t) ∧
    Bonds K (a.u t) (a.b t) ∧ selection γ (a.u t) (a.q t) ∧
    a.m t = τ • a.v t + a.b t + a.q t + P (a.u t) - a.g t

variable {D} {K : Ambient d → Ambient d → ℝ} {γ : ℝ → ℝ → Prop}
    {P : Field D → Field D} {τ T : ℝ} {a : Run D}

theorem Driven.flux_integrable (h : Driven D K γ P τ T a) :
    IntegrableOn a.p (Icc 0 T) := h.flux.integrable (by norm_num)

theorem Driven.test (h : Driven D K γ P τ T a) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T)
    {z : Field D} {p : Vector D} (hz : (grad D).test z p) :
    ⟪a.u t - a.u 0,z⟫ = -⟪DissipativePrimitive.accum a.p t,p⟫ :=
  h.balance.balance hT h.flux_integrable t ht z p hz

end NonLocalLib.Kernel.RegionField
