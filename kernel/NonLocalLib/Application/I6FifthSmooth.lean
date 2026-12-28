module

public import NonLocalLib.Application.I6FifthEnergy
public import NonLocalLib.Application.I6FifthStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth approximation of the form domain over the same partition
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

def costFactor (A : ℝ) := 2*A + A^2 + A^3

theorem factor_bound (ha : 1 ≤ A) :
    2*A ≤ costFactor A ∧ A^2 ≤ costFactor A ∧ A^3 ≤ costFactor A := by
  have hp : 0 < A := zero_lt_one.trans_le ha
  unfold costFactor
  exact ⟨by linarith [sq_nonneg A,show 0 ≤ A^3 by positivity],
    by linarith [show 0 ≤ A^3 by positivity],by linarith [sq_nonneg A]⟩

namespace Form
variable (D : Form T B A)

include D in
theorem smooth_approx (P : Physical T A ρ) (u : F) {δ : ℝ} (hd : 0 < δ) :
    ∃ f : Field d, ‖B.inc u - readField T f.cont‖^2 ≤ δ ∧
      ρ * T.totalGrad f ≤ costFactor A * ‖u‖^2 + δ := by
  have hz : D.pair u ∈ zeroSpace T := by rw [← D.domain]; exact ⟨u,rfl⟩
  have h₁ : ∀ᶠ z : PairSpace T in 𝓝 (D.pair u), ‖B.inc u - z.1‖^2 < δ := by
    have hc : Continuous (fun z : PairSpace T => ‖B.inc u - z.1‖^2) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [pair] using hd))
  have h₂ : ∀ᶠ z : PairSpace T in 𝓝 (D.pair u), A*‖z.2‖^2 < costFactor A * ‖u‖^2 + δ := by
    have hc : Continuous (fun z : PairSpace T => A * ‖z.2‖^2) := by fun_prop
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    have h := mul_le_mul_of_nonneg_left (D.gradient_cost P.factor u) (zero_le_one.trans P.factor)
    rw [← mul_assoc,← pow_two] at h
    exact lt_add_of_le_of_pos (h.trans (mul_le_mul_of_nonneg_right
      (factor_bound P.factor).2.1 (sq_nonneg _))) hd
  obtain ⟨z,⟨hz₁,hz₂⟩,f,_,rfl⟩ := mem_closure_iff_nhds.mp hz _ (h₁.and h₂)
  exact ⟨f,hz₁.le,(P.grad_total f).trans hz₂.le⟩

#print axioms smooth_approx

end Form

end NonLocalLib.Application.I6.Graded.Fifth
