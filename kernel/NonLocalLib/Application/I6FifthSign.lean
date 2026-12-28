module

public import NonLocalLib.Application.I6FifthEpigraph
public import NonLocalLib.Application.I6FifthRealTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace signs in terms of the ordinary Dirichlet form domain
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

namespace Ordinary
variable {τ : Measure (Plane d)} [IsFiniteMeasure τ]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [CompleteSpace F] (O : Ordinary T τ G) (D : Form T B A) {L : ℝ}

include D
omit [IsFiniteMeasure τ] in
theorem trace_zero_iff (hl : collars T τ L) (ha : 1 ≤ A) (w : G) :
    O.trace w = 0 ↔ O.val w ∈ Set.range B.inc := by
  constructor
  · exact O.kernel_exists D hl ha
  rintro ⟨v,hv⟩
  have he : O.form D v = w := O.injective ((O.image D v).trans hv)
  rw [← he,O.zero D]

-- claim: I6-t5-10@1
/-- Condition (3.4) can be checked without selecting a normalization
of surface measure. Only the positive and negative parts giving the
respective violations must belong to the zero-boundary space. -/
theorem sign_iff (hl : collars T τ L) (ha : 1 ≤ A) (lo hi : G) :
    O.trace lo ≤ 0 ∧ 0 ≤ O.trace hi ↔
      O.val lo ⊔ 0 ∈ Set.range B.inc ∧ O.val hi ⊓ 0 ∈ Set.range B.inc := by
  obtain ⟨u,hu,htu,_⟩ := O.join_exists lo 0
  obtain ⟨v,hv,htv,_⟩ := O.meet_exists hi 0
  simp only [map_zero] at hu hv htu htv
  rw [← hu,← hv,← O.trace_zero_iff D hl ha,← O.trace_zero_iff D hl ha,htu,htv,
    sup_eq_right,inf_eq_right]

#print axioms sign_iff

end Ordinary

namespace LipschitzBase
variable [NeZero d] (G : LipschitzBase T)

def surface : Measure (Plane d) := G.strips.choose

instance finite : IsFiniteMeasure G.surface := G.strips.choose_spec.1

def height : ℝ := G.strips.choose_spec.2.choose

theorem geometric : Strips T G.surface G.height := G.strips.choose_spec.2.choose_spec

def ordinary : Ordinary T G.surface (HOne T) := G.geometric.ordinary

/-- A complete control-space realization on any bounded Lipschitz
base represented by the mesh. All strip data are constructed. -/
def data [CompleteSpace F] (D : Form T B A) (ha : 1 ≤ A) :
    letI := G.ordinary.lattice
    LatticeData B (HOne T) (Lp ℝ 2 G.surface) := G.geometric.latticeData D ha

#print axioms data

end LipschitzBase

end NonLocalLib.Application.I6.Graded.Fifth
