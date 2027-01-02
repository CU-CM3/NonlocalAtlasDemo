module

public import NonLocalLib.Application.P5EnergyForm
public import NonLocalLib.Kernel.BondPrinciples
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P5 · Bundling the concrete Hilbert domain of (2.4)

State is definitionally the closed subspace. Packaging its instances
once avoids repeated reduction through two subtypes and an L² product.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.BondMinimum

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

def State (Ω U : Set (V d)) (ρ : ℝ → ℝ) : Type := admissible Ω U ρ

instance : NormedAddCommGroup (State Ω U ρ) :=
  inferInstanceAs (NormedAddCommGroup (admissible Ω U ρ))
instance : InnerProductSpace ℝ (State Ω U ρ) :=
  Submodule.innerProductSpace (admissible Ω U ρ)
instance : CompleteSpace (State Ω U ρ) := admissible_complete

def J (Ω U : Set (V d)) (ρ : ℝ → ℝ) : State Ω U ρ →L[ℝ] H Ω := disp Ω U ρ

def S (Ω U : Set (V d)) (ρ : ℝ → ℝ) : State Ω U ρ →L[ℝ] Lp ℝ 2 (both Ω) := strain Ω U ρ

theorem Region.coerc (h : Region Ω U ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ ‖S Ω U ρ u‖ ^ 2 := h.coercive

theorem Region.compactJ (h : Region Ω U ρ) (hr : Singular d ρ) :
    CompactThrough (J Ω U ρ) := h.compact_disp hr

theorem Region.sq (h : Region Ω U ρ) (u : State Ω U ρ) :
    ‖S Ω U ρ u‖ ^ 2 = energy ρ (J Ω U ρ u) := h.squared u

theorem Region.pairing (h : Region Ω U ρ) (u v : State Ω U ρ) :
    ⟪S Ω U ρ u,S Ω U ρ v⟫ = paired ρ (J Ω U ρ u) (J Ω U ρ v) := h.identify u v

end NonLocalLib.Application.P5
