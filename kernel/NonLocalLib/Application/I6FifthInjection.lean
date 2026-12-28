module

public import NonLocalLib.Application.I6FifthLaplacian
public import NonLocalLib.Application.I6FifthEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Injectivity of the Dirichlet inclusion from its gradient graph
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
variable (D : Form T B A)

theorem gradient_zero {u : F} (h0 : B.inc u = 0) : D.grad u = 0 := by
  have hz : D.pair u ∈ zeroSpace T := by rw [← D.domain]; exact ⟨u,rfl⟩
  have hc : IsClosed {z : PairSpace T | ⟪D.grad u,z.2⟫ = 0} :=
    isClosed_eq (continuous_const.inner continuous_snd) continuous_const
  have he : ⟪D.grad u,D.grad u⟫ = 0 := by
    refine closure_minimal ?_ hc hz
    rintro _ ⟨f,_,rfl⟩
    change ⟪D.grad u,readField T f.cgrad⟫ = 0
    rw [D.green,h0,inner_zero_left,neg_zero]
  exact inner_self_eq_zero.mp he

include D in
theorem injective (ha : 1 ≤ A) : Function.Injective B.inc := by
  intro u v he
  have hz : B.inc (u-v) = 0 := by rw [map_sub,he,sub_self]
  have hh := D.energy_cost ha (u-v)
  rw [hz,D.gradient_zero hz] at hh
  have h : ‖u-v‖^2 = 0 := le_antisymm (by simpa using hh) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

#print axioms injective

end Form

end NonLocalLib.Application.I6.Graded.Fifth
