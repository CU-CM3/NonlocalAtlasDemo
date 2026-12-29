module
public import NonLocalLib.Application.I6StrongLoad
public import NonLocalLib.Application.I6StrongDense
public import NonLocalLib.Application.I6GradedSynthesis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · A nonzero load obstruction cannot have finite Dirichlet energy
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
namespace Form

variable (D : Form T B A) [CompleteSpace F]
variable {z : Lp ℝ 2 (baseVol T)}

def annihilates (z : Lp ℝ 2 (baseVol T)) : Prop :=
  ∀ x ∈ D.loads, ⟪x,z⟫ = 0

theorem annihilator_criterion :
    D.completeTests ↔ ∀ z, D.annihilates z → z = 0 := by
  unfold completeTests annihilates
  simp_rw [D.weak_iff]

theorem no_energy (ha : 1 ≤ A) (hm : D.regularMatrix)
    (hz : D.annihilates z) (hi : z ∈ Set.range B.inc) : z = 0 := by
  obtain ⟨v,rfl⟩ := hi
  have hc : IsClosed {u : F | ⟪u,v⟫ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hzero : ⟪v,v⟫ = 0 := by
    refine closure_minimal ?_ hc (D.strong_dense ha v)
    intro w hw
    obtain ⟨x,rfl⟩ := D.strong_load ha hm w hw
    change ⟪B.inc.adjoint x,v⟫ = 0
    rw [B.inc.adjoint_inner_left]
    exact hz x hw
  rw [real_inner_self_eq_norm_sq] at hzero
  rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hzero),map_zero]

theorem no_sobolev (ha : 1 ≤ A) (hm : D.regularMatrix)
    (hz : D.annihilates z) (hn : z ≠ 0) (R : ℝ) : ¬ B.sob 1 z R :=
  fun h => hn (D.no_energy ha hm hz h.realize)

theorem on_modes (hz : D.annihilates z) (i : ℕ) (hi : B.mode i ∈ D.strong) :
    ⟪B.basis i,z⟫ = 0 := by
  apply hz
  change B.inc.adjoint (B.basis i) ∈ D.strong
  rw [solve_mode]
  exact D.strong.smul_mem _ hi

#print axioms annihilator_criterion
#print axioms no_energy
#print axioms no_sobolev
#print axioms on_modes

end Form

end NonLocalLib.Application.I6.Graded.Fifth
