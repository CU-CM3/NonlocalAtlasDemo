module
public import NonLocalLib.Application.N11PaperSpectrum
public import NonLocalLib.Kernel.PlaneMesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · Summation over full exterior faces, with no edge conventions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Triangulation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
open scoped ContDiff
variable {d : ℕ} {x y : Space d} {t : ℝ}
variable {ι σ : Type*} [Fintype σ] {s C hmin h : ℝ} {φ : ι → Space d → ℝ}
    (m : Triangulation φ (2*s) C hmin h)
    [LinearOrder σ] {W : ∀ i, Walls (m.T i) σ} (em : Walls.Matching W)

def geometricFlux (x : Space d) := ∑ u ∈ em.interfaces.outer,
    ∫ y in (W u.1).face u.2, ⟪(W u.1).normal u.2,x-y⟫ /
      dist x y ^ ((d:ℝ)+2*s) ∂area ((W u.1).normal u.2) ((W u.1).offset u.2)

theorem geometric_eq (x : Space d) : m.geometricFlux em x = m.flux em.interfaces x := by
  rw [geometricFlux,flux]
  exact Finset.sum_congr rfl fun u _ =>
    setIntegral_congr_set ((W u.1).edge_free u.2).symm

variable [Fintype ι] [NeZero d]

-- claim: N11-t5@1
/-- The matrix entries computed over full unpaired facets agree
with the zero-extension formula. Start from the half-space description
of the mesh with matched geometric faces, with no measure-theoretic
edge assignments or integration-by-parts conditions among the inputs. -/
theorem geometric_entry (hp : 0 < s) (hl : s < 1) (i j : ι) :
    entry (2*s) (normalizer d s/2) φ i j =
      normalizer d s / 2 * (∫ x in m.body, ∫ y in m.body, mixed (2*s) (φ i) (φ j) (x,y)) +
      normalizer d s / (2*s) * ∫ x in m.body, φ i x * φ j x * m.geometricFlux em x := by
  simp_rw [m.geometric_eq em]
  exact (m.original_entry em.interfaces hp hl i j).symm

#print axioms geometric_eq
#print axioms geometric_entry

end NonLocalLib.Application.N11.Critical.Triangulation
