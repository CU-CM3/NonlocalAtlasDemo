module

public import NonLocalLib.Application.I6FifthGraphStrips
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From local Lipschitz epigraphs to the normalized graph condition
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

/-- Local graph coordinates. The tangential projection may take values
in the ambient space. Only the graph over the projected ball matters. -/
structure LocalGraph (T : Board d h C N ι σ) (c : Plane d) where
  R : ℝ
  positive : 0 < R
  v : Plane d
  horizontal : Plane d →L[ℝ] Plane d
  height : Plane d →L[ℝ] ℝ
  transverse : horizontal v = 0
  unit : height v = 1
  graph : Plane d → ℝ
  k : ℝ≥0
  reg : LipschitzOnWith k graph (horizontal '' ball c R)
  epigraph : ∀ x ∈ ball c R, x ∈ body T ↔ graph (horizontal x) ≤ height x

theorem LocalGraph.chart {c : Plane d} (P : LocalGraph T c) : Nonempty (Chart T c) := by
  obtain ⟨g,hg,h⟩ := P.reg.extend_real
  refine ⟨P.R,P.positive,P.v,fun x => P.height x - g (P.horizontal x),_,
    P.height.lipschitzWith.sub (hg.comp P.horizontal.lipschitzWith),?_,?_⟩
  · intro x t
    simp only [map_add,map_smul,P.transverse,P.unit,smul_zero,add_zero,smul_eq_mul,mul_one]
    ring
  intro x hx
  rw [P.epigraph x hx,sub_nonneg,h (mem_image_of_mem _ hx)]

theorem local_cover (localCharts : ∀ c ∈ frontier (body T), Nonempty (LocalGraph T c)) :
    LipschitzBase T := by
  intro c hc
  obtain ⟨p⟩ := localCharts c hc
  exact p.chart

#print axioms local_cover

end NonLocalLib.Application.I6.Graded.Fifth
