module

public import NonLocalLib.Application.P5State
public import NonLocalLib.Kernel.BondPrinciples
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P5 · Nonlinear equilibrium, journal edition (2014), pp. 178–179

Use the exact test closure of (2.4) and the energy of (4.6). Continuity
with respect to the L² norm is imposed on the domain of the potential
only. The convex alternative uses a local upper bound at zero.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.BondMinimum

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

def functional (ψ : State Ω U ρ → ℝ) (b : StrongDual ℝ (State Ω U ρ))
    (u : State Ω U ρ) : ℝ := energy ρ (J Ω U ρ u) / 2 + ψ u - b u

def Minimum (ψ : State Ω U ρ → ℝ) (b : StrongDual ℝ (State Ω U ρ))
    (u : State Ω U ρ) := ∀ y, functional ψ b u ≤ functional ψ b y

variable {ψ : State Ω U ρ → ℝ} {b : StrongDual ℝ (State Ω U ρ)}

theorem Region.nonlinear (h : Region Ω U ρ) (b : StrongDual ℝ (State Ω U ρ))
    {L θ : ℝ} (hθ : θ < 1 / 2) (hl : ∀ u, L - θ * energy ρ (J Ω U ρ u) ≤ ψ u) :
    (Singular d ρ → ContinuousThrough (X:=State Ω U ρ) (Z:=H Ω) (J Ω U ρ) ψ →
      ∃ u, Minimum ψ b u) ∧
    (ConvexOn ℝ univ ψ → (∃ B, ∀ᶠ x in 𝓝 0, ψ x ≤ B) → ∃! u, Minimum ψ b u) ∧
    ∀ u, Minimum ψ b u → ∀ (v : State Ω U ρ) (D : ℝ),
      HasDerivAt (fun t : ℝ => ψ (u + t • v)) D 0 →
      paired ρ (J Ω U ρ u) (J Ω U ρ v) + D = b v := by
  exact principles (X:=State Ω U ρ) (Y:=Lp ℝ 2 (both Ω)) (Z:=H Ω)
    (S Ω U ρ) (J Ω U ρ) (fun u => energy ρ (J Ω U ρ u))
    (fun u v => paired ρ (J Ω U ρ u) (J Ω U ρ v))
    h.sq h.pairing h.coerc b ψ L θ hθ hl (Singular d ρ) h.compactJ

end NonLocalLib.Application.P5
