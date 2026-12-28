module

public import NonLocalLib.Application.I6FifthCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density of the right-hand sides from individual Dirichlet modes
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

variable [CompleteSpace F]
namespace Form
variable (D : Form T B A)

/-- The weak solve of a single eigenfunction is the eigenfunction
divided by its eigenvalue in the form space. -/
theorem solve_mode (B : Base (Lp ℝ 2 (baseVol T)) F) (i : ℕ) :
    B.inc.adjoint (B.basis i) = (B.e i)⁻¹ • B.mode i := by
  apply ext_inner_right ℝ
  intro v
  rw [B.inc.adjoint_inner_left,real_inner_smul_left,B.weak,
    ← mul_assoc,inv_mul_cancel₀ (B.e_pos i).ne',one_mul]

theorem uniq_load (B : Base (Lp ℝ 2 (baseVol T)) F) :
    Function.Injective B.inc.adjoint := by
  intro x y he
  apply coeff_ext B.basis
  intro i
  rw [← B.image i,← B.inc.adjoint_inner_right,← B.inc.adjoint_inner_right,he]

def sourceDomain := {u : F | u ∈ D.strong ∧ u ∈ Set.range B.inc.adjoint}

theorem source_dense (modes : ∀ i, B.mode i ∈ D.strong) :
    Dense (Function.invFun B.inc.adjoint '' D.sourceDomain) := by
  intro x
  apply mem_closure_of_tendsto (B.load_limit x)
  apply Eventually.of_forall
  intro S
  let y := B.load S (B.coeff x)
  have hy : B.inc.adjoint y ∈ D.strong := by
    unfold y Base.load
    rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,solve_mode]
    exact D.strong.smul_mem _ (D.strong.smul_mem _ (modes i))
  exact ⟨_,⟨hy,⟨y,rfl⟩⟩,Function.leftInverse_invFun (uniq_load B) y⟩

#print axioms source_dense

end Form

namespace Hats
variable [Fintype σ] {D : Form T B A} (L : Hats D)

-- claim: I6-t5-3@1
/-- Combining (3.3) with qualitative H² membership of the individual
eigenfunctions is sufficient. Neither an estimate on their sums nor
density of strong right-hand sides is an input. The membership itself
is not asserted to follow from the displayed estimate (3.3). -/
theorem horizontal (P : Physical T A ρ) (hh : h ≤ A) (hb : BoundaryPicks T)
    (hell : Elliptic D) (modes : ∀ i, B.mode i ∈ D.strong) :
    (L.coordinates P hh).Regular := by
  apply (L.coordinates P hh).regular_of_dense D.sourceDomain (Function.invFun B.inc.adjoint)
    (fun _ hu => Function.invFun_eq hu.2) _ D.cont_pair (D.source_dense modes)
  intro u hu
  apply L.regular_core P hh hb hell u hu.1
  intro w
  rw [← B.inc.adjoint_inner_left,Function.invFun_eq hu.2]

#print axioms horizontal

end Hats

end NonLocalLib.Application.I6.Graded.Fifth
