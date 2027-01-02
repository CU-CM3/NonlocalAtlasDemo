module

public import NonLocalLib.Application.P5Wells
public import NonLocalLib.Application.P5Shift
public import NonLocalLib.Application.P5Potential
public import NonLocalLib.Kernel.SignedConclusion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P5 · Solvability under a volume constraint, journal edition (2014)

The leading form is the projected jump integral. The signed part uses
the factor two in §3 and (4.1). LinearResult distinguishes the spectrum
of the usual displacement operator from the set of exceptional coupling
parameters in (4.3). It also supplies the strict minimum for small
couplings independently of the compactness hypothesis.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.BondMinimum

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

open SignedEquilibrium

variable {a : ℝ → ℝ}

def LinearTheory (Ω U : Set (V d)) (ρ a : ℝ → ℝ) :=
  LinearResult (J Ω U ρ) (fun u v => paired ρ (J Ω U ρ u) (J Ω U ρ v))
    (negativeF a) (Singular d ρ ∨ Collar Ω U a)

theorem Region.linear (h : Region Ω U ρ) (ha : Signed d a) : LinearTheory Ω U ρ a := by
  obtain ⟨G,hg,hp⟩ := h.shift_exists ha
  exact linear_result (S Ω U ρ) (J Ω U ρ) _ _ _ h.pairing h.coerc ha.symm G hg hp

-- claim: P5-result-1@2
/-- Theorems 4.2–4.6, pp. 177–179. On the exact graph closure of smooth
tests, solve the signed linear problem off resonance and obtain strict
minimality at small coupling. For nonlinear energies distinguish existence
by compactness from uniqueness by convexity. Directional differentiability
gives the equilibrium equation at any minimum. -/
theorem equilibrium (h : Region Ω U ρ) :
    (∀ a, Signed d a → LinearTheory Ω U ρ a) ∧
    (∀ [NeZero d], (interior U).Nonempty → Singular d ρ →
      ∃ (ψ : State Ω U ρ → ℝ) (K : ℝ), (∀ u, -K ≤ ψ u ∧ ψ u ≤ 0) ∧
        ContinuousThrough (J Ω U ρ) ψ ∧ ContDiff ℝ ⊤ ψ ∧
        ∃ u, u ≠ -u ∧ Minimum ψ 0 u ∧ Minimum ψ 0 (-u)) ∧
    ∀ (ψ : State Ω U ρ → ℝ) (b : StrongDual ℝ (State Ω U ρ))
      (L θ : ℝ), θ < 1 / 2 → (∀ u, L - θ * energy ρ (J Ω U ρ u) ≤ ψ u) →
    (Singular d ρ → ContinuousThrough (J Ω U ρ) ψ → ∃ u, Minimum ψ b u) ∧
    (ConvexOn ℝ univ ψ → (∃ B, ∀ᶠ x in 𝓝 0, ψ x ≤ B) → ∃! u, Minimum ψ b u) ∧
    ∀ u, Minimum ψ b u → ∀ (v : State Ω U ρ) (D : ℝ),
      HasDerivAt (fun t : ℝ => ψ (u + t • v)) D 0 →
      paired ρ (J Ω U ρ u) (J Ω U ρ v) + D = b v :=
  ⟨fun _ ha => h.linear ha,by intro _ hu hr; exact two_states h hu hr,
    fun _ b _ _ hθ hl => h.nonlinear b hθ hl⟩

#print axioms equilibrium

end NonLocalLib.Application.P5
