module

public import NonLocalLib.Application.I6FluxDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Weak realization of the full matrix load

Close the estimate in the Dirichlet form domain, recover an L² error by the Riesz representation, and retain its quantitative bound. There is no differentiability premise on the Lipschitz entries.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form.Entries
variable {D : Form T B A} (M : D.Entries) {E : Axes d}
    {f : Field d} (p : E.Test f.u) (hx : E.region T)

variable {v : F} (hv : D.grad v = readField T f.cgrad)
include p hx hv

theorem full_defect (w : F) :
    |⟪readField T (M.contraction_cont p),B.inc w⟫ + ⟪D.act v,D.grad w⟫| ≤
      (d:ℝ)^2 * (M.l*‖D.grad v‖*‖B.inc w‖) := by
  have hz : D.pair w ∈ zeroSpace T := by rw [← D.domain]; exact ⟨w,rfl⟩
  have hc : IsClosed {z : PairSpace T |
      |⟪readField T (M.contraction_cont p),z.1⟫ + ⟪D.act v,z.2⟫| ≤
        (d:ℝ)^2 * (M.l*‖D.grad v‖*‖z.1‖)} :=
    isClosed_le ((continuous_const.inner continuous_fst).add
      (continuous_const.inner continuous_snd)).abs
      (continuous_const.mul (continuous_const.mul continuous_fst.norm))
  refine closure_minimal ?_ hc hz
  rintro _ ⟨w,hw,rfl⟩
  exact M.compact_defect p hx hv hw

theorem recover [CompleteSpace F] (ha : 1 ≤ A) :
    ∃ y : Lp ℝ 2 (baseVol T), B.inc.adjoint y = v ∧
      ‖y + readField T (M.contraction_cont p)‖ ≤
        (d:ℝ)^2 * M.l * ‖D.grad v‖ + A * ‖B.inc v‖ := by
  let c := readField T (M.contraction_cont p)
  let r := (d:ℝ)^2 * M.l * ‖D.grad v‖
  have hn : 0 ≤ r := mul_nonneg (mul_nonneg (sq_nonneg _) M.l.coe_nonneg) (norm_nonneg _)
  have hb (w : F) : |⟪B.inc.adjoint (c-D.pot (B.inc v)) + v,w⟫| ≤ r * ‖B.inc w‖ := by
    rw [inner_add_left,B.inc.adjoint_inner_left,inner_sub_left,M.mixed_form v w,
      show ⟪c,B.inc w⟫ - ⟪D.pot (B.inc v),B.inc w⟫ + (⟪D.act v,D.grad w⟫ +
        ⟪D.pot (B.inc v),B.inc w⟫) = ⟪c,B.inc w⟫ + ⟪D.act v,D.grad w⟫ by ring]
    simpa only [r,c,mul_assoc] using M.full_defect p hx hv w
  obtain ⟨e,he,he'⟩ := recover_load B.inc (D.injective ha) _ hn hb
  refine ⟨e + D.pot (B.inc v) - c,?_,?_⟩
  · rw [map_sub,map_add,he,map_sub]
    abel
  rw [sub_add_cancel]
  exact (norm_add_le _ _).trans (add_le_add he' (Gap.potential D v ha))

#print axioms recover

end Form.Entries

end NonLocalLib.Application.I6.Graded.Fifth
