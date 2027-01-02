module

public import NonLocalLib.Kernel.TorusFields
public import NonLocalLib.Kernel.RadialMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Radial interactions on the flat unit torus

Distances are computed coordinatewise on the circle and combined
in the Euclidean norm. This also fixes the support cutoff.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.TorusFields

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel.ConservedPhase
open UnitAddTorus

open NonLocalLib.Kernel.RadialMass

abbrev Flat (d : ℕ) := PiLp 2 (fun _ : Fin d => UnitAddCircle)
def diameter (d : ℕ) := diam (univ : Set (Flat d))

variable {d : ℕ}

def radius (x y : Space d) := dist (WithLp.toLp 2 x : Flat d) (WithLp.toLp 2 y)

theorem radius_sq (x y : Space d) :
    radius x y = Real.sqrt (∑ i, dist (x i) (y i) ^ 2) :=
  PiLp.dist_eq_of_L2 _ _

theorem diameter_pos (hd : 0 < d) : 0 < diameter d := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let : CompactSpace (Flat d) := (PiLp.homeomorph 2 (fun _ : Fin d => UnitAddCircle)).symm.compactSpace
  exact Metric.diam_pos nontrivial_univ Metric.isBounded_of_compactSpace

def bond (d : ℕ) (ρ : ℝ → ℝ → ℝ) (ε : ℝ) (x y : Space d) :=
  ρ ε (radius x y) / (radius x y)^2

theorem bond_nonneg {ρ : ℝ → ℝ → ℝ} {M ε : ℝ} (h : Family d (diameter d) M ρ)
    (he : 0 < ε) (x y : Space d) : 0 ≤ bond d ρ ε x y :=
  div_nonneg (h.positive ε he _) (sq_nonneg _)

theorem bond_symm (ρ : ℝ → ℝ → ℝ) (ε : ℝ) (x y : Space d) :
    bond d ρ ε x y = bond d ρ ε y x := by simp only [bond,radius,dist_comm]

theorem kernels (hd : 0 < d) {M : ℝ} (hM : 0 < M) :
    ∃ ρ, Family d (diameter d) M ρ ∧
    ∀ ε, 0 < ε → (∀ x y, 0 ≤ bond d ρ ε x y) ∧ ∀ x y, bond d ρ ε x y = bond d ρ ε y x := by
  have h := profile_family d (diameter_pos hd) hM
  exact ⟨_,h,fun ε he => ⟨bond_nonneg h he,bond_symm _ ε⟩⟩

end NonLocalLib.Kernel.TorusFields
