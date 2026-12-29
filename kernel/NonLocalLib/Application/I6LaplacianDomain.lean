module
public import NonLocalLib.Application.I6GraphEquivalence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · A domain condition independent of the scalar coefficient and the spectral basis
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

/-- Weak graph of the Dirichlet Laplacian. The pair consists of the value
and its gradient. The graph uses only the underlying base and measure. -/
def lapGraph (T : Board d h C N ι σ) (u : PairSpace T) (g : Lp ℝ 2 (baseVol T)) :=
  u ∈ zeroSpace T ∧ ∀ t ∈ zeroSpace T, ⟪g,t.1⟫ = ⟪u.2,t.2⟫

/-- An extra property of the domain. No estimate or uniform constant
is included. This does not assume any strong solvability for (1.5). -/
def lapRegular (T : Board d h C N ι σ) : Prop :=
  ∀ u g, lapGraph T u g → ∃ q, (u,q) ∈ secondGraph T

namespace Form
variable (D : Form T B A)

theorem graph_pair (v : F) (g : Lp ℝ 2 (baseVol T)) :
    lapGraph T (D.pair v) g ↔ D.poisson g v := by
  unfold lapGraph
  rw [← D.domain]
  constructor
  · exact fun H w => H.2 _ ⟨w,rfl⟩
  intro h
  refine ⟨⟨v,rfl⟩,?_⟩
  rintro _ ⟨w,rfl⟩
  exact h w

theorem lap_test :
    lapRegular T ↔ ∀ v : F, (∃ g, D.poisson g v) → v ∈ D.strong := by
  constructor
  · rintro ht v ⟨g,hg⟩
    exact ht _ g ((D.graph_pair v g).mpr hg)
  intro ht u g hu
  have hv := hu.1
  rw [← D.domain] at hv
  obtain ⟨v,rfl⟩ := hv
  exact ht v ⟨g,(D.graph_pair v g).mp hu⟩

variable [CompleteSpace F] [NeZero d]

-- claim: I6-t5-3@1
/-- For symmetric positive Lipschitz scalar diffusion the question whether
all weak L² solutions are strong is exactly the same question for the
Dirichlet Laplacian on this domain. No H² estimate is used either way. -/
theorem scalar_regular_iff (ha : 1 ≤ A) (hs : D.scalarDiffusion) :
    (∀ g, B.inc.adjoint g ∈ D.strong) ↔ lapRegular T := by
  obtain ⟨G⟩ := D.gap_exists hs ha
  rw [D.lap_test]
  simp_rw [← G.same_domain ha]
  constructor
  · rintro h _ ⟨g,rfl⟩
    exact h g
  exact fun h g => h _ ⟨g,rfl⟩

theorem scalar_tests_iff (ha : 1 ≤ A) (hs : D.scalarDiffusion) (he : Elliptic D) :
    D.completeTests ↔ lapRegular T := by
  rw [← D.scalar_regular_iff ha hs,D.dual]
  exact ⟨D.complete_range he,fun h x => subset_closure (h x)⟩

#print axioms graph_pair
#print axioms lap_test
#print axioms scalar_regular_iff
#print axioms scalar_tests_iff

end Form

end NonLocalLib.Application.I6.Graded.Fifth
