module

public import NonLocalLib.Application.G8EquationRegularity
public import NonLocalLib.Application.G8Labels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing classical divergence in the label-free region
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [FiniteDimensional ℝ E]
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E}
local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

theorem dual_swap (D H : E →L[ℝ] ℝ) : D (J H) = H (J D) := by
  rw [← InnerProductSpace.toDual_symm_apply (y:=D),
    ← InnerProductSpace.toDual_symm_apply (y:=H),real_inner_comm]

theorem ClassicalOn.current (hu : ClassicalOn U W u G σ) (ho : IsOpen U) (hx : x ∈ U)
    (hw : DifferentiableAt ℝ W x) (hp : 0 < W x) :
    DifferentiableAt ℝ (Barrier.current W u) x ∧ Barrier.div (Barrier.current W u) x = 0 := by
  let P := fun z => J (G z)
  have he : Barrier.current W u =ᶠ[𝓝 x] W • P := by
    filter_upwards [ho.eventually_mem hx] with z hz
    change W z • J (fderiv ℝ u z) = W z • J (G z)
    rw [(hu _ hz).1.fderiv]
  have hd := (LinearIsometryEquiv.hasFDerivAt J).comp x (hu x hx).2.1.hasFDerivAt
  have hf := hw.hasFDerivAt.smul hd
  refine ⟨hf.differentiableAt.congr_of_eventuallyEq he,?_⟩
  let T := fderiv ℝ P x
  have ht (v) : T v = J (fderiv ℝ G x v) := by
    rw [show T = _ from hd.fderiv]
    rfl
  let B := stdOrthonormalBasis ℝ E
  have hl : LinearMap.trace ℝ E T.toLinearMap = G x (drift W x) := by
    rw [LinearMap.trace_eq_sum_inner _ B,← (hu x hx).2.2.2 B]
    apply Finset.sum_congr rfl
    intro i _
    change ⟪B i,T (B i)⟫ = _
    rw [ht,real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hT : fderiv ℝ (Barrier.current W u) x =
      W x • T + (fderiv ℝ W x).smulRight (P x) := by
    rw [he.fderiv_eq]
    exact (hw.hasFDerivAt.smul (show DifferentiableAt ℝ P x from hd.differentiableAt).hasFDerivAt).fderiv
  rw [Barrier.div,hT]
  change LinearMap.trace ℝ E (W x • T.toLinearMap +
    (fderiv ℝ W x).toLinearMap.smulRight (P x)) = _
  rw [map_add,map_smul,LinearMap.trace_smulRight,hl]
  change W x * G x (drift W x) + (fderiv ℝ W x) (J (G x)) = 0
  rw [dual_swap,drift,map_smul,smul_eq_mul]
  field_simp
  ring

end NonLocalLib.Application.G8.WeightedEq
