module

public import NonLocalLib.Application.M11Branches
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, Theorem 3.3 with multivalued graphs

Only the phase is assumed unique in the paper. The example tests
whether the auxiliary convergence statements on p. 131 can be read
along all radii. The extracted convergences in §5 are consistent with
both limits exhibited here.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M11.Limit

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase ViscousPhase RegionField RadialMass
open AbsoluteGraph SelectionLimit PhaseTests

variable {d : ℕ} (D : Region d)

structure Conclusion (τ : ℝ) (ν : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop where
  data : Data D ρ
  symmetry : ∀ ε x y, kernel d ρ ε x y = kernel d ρ ε y x
  normal : ∀ r, ∃ f : Ambient d → ℝ, (⇑(Const (vol D) r) =ᵐ[vol D] f) ∧ ContDiff ℝ 2 f ∧
    ∀ x ∈ frontier D.domain, ∀ n : Ambient d, fderiv ℝ f x n = 0
  existence : ∀ ε, 0 < ε →
    StationaryNonlocal D (ν ε) (kernel d ρ ε) (start D ε) (path D ε)
  phaseUnique : LocalUnique D τ ∧
    ∀ ε, 0 < ε → NonlocalUnique D (ν ε) (kernel d ρ ε)
  prescribed : ∀ ε, 0 < ε →
    Determined D (ν ε) (kernel d ρ ε) (state ε) (side ε)
  convergence : Phase D
  extracted : Branches D τ
  obstruction : Failure D
  diagnostic : ∀ u q : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] 0, u ε ≠ 0 ∧ Supports (u ε) (q ε)) →
    ((∃ v, weakLimit (fun ε => line 2 (Const (vol D) (q ε))) v) ↔
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ ε in 𝓝[>] 0, q ε = s)

-- claim: M11-t3-3@2
/-- For each limiting viscosity, including zero, unique nonlocal
triples can have a uniformly converging phase and two different local
limits for the auxiliary fields. Every null sequence admits extraction. -/
theorem neumann_branches (hd : d = 2 ∨ d = 3) :
    Setup d ∧ Viscosity 1 (fun _ => 1) ∧ Viscosity 0 id ∧
    ∀ τ ν, Viscosity τ ν → ∀ ρ, Normal d ρ → Conclusion D τ ν ρ := by
  refine ⟨setup hd,positive_example,pure_example,?_⟩
  intro τ ν hν ρ hρ
  have hu : ∀ ε, 0 < ε → NonlocalUnique D (ν ε) (kernel d ρ ε) :=
    fun _ he => unique_nonlocal D (hν.2.1 _ he) (hρ.nonneg he)
  exact ⟨data D ρ,symmetry ρ,classical_normal D,
    fun _ he => steady_nonlocal D _ _ ((forced he).mpr rfl),⟨unique_local D hν.1,hu⟩,
    fun ε he => fixed_selection D (hu ε he) ((forced he).mpr rfl) (fun _ => (forced he).mp),
    phase D,branches D τ,failure D,fun _ _ h => criterion_constant D h⟩

#print axioms neumann_branches

end NonLocalLib.Application.M11.Limit
