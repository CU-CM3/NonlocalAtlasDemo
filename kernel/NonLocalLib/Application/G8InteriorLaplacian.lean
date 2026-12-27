module

public import NonLocalLib.Application.G8InteriorIdentify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The trace of the smoothed Hessian is the average of the source
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable [Nontrivial E]

omit [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem scalar_avg (hg : Integrable G μ) (v : E) (r : ℝ) :
    (fun y => avg μ G r y v) = wave μ weight (fun z => G z v) r := by
  ext x
  have dc (t : ℝ) (A : E →L[ℝ] ℝ) : (t • A) v = t * A v := rfl
  simp only [avg,wave,dc,ContinuousLinearMap.integral_apply (scale_int hg _ _),
    smul_eq_mul,mul_comm (G _ v)]

omit [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem diagonal (h : Weak μ Ω u G F) (hr : 0 < r)
    (hi : closedBall x (2*r) ⊆ Ω) (v : E) :
    second μ G r x v v = -(r^dim)⁻¹ *
      ∫ y, directional (fun z => weight (coord x r z)) v y * G y v ∂μ := by
  have hd := (h.compare_grad hr hi).differentiableAt.hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)
  rw [scalar_avg h.grad] at hd
  have he := congrArg (fun l : E →L[ℝ] ℝ => l v)
    (hd.unique (weight_kernel.derivative (eval_int h.grad v) r x))
  have h₁ : second μ G r x v v =
      (-r⁻¹) * (wave μ (fderiv ℝ weight) (fun z => G z v) r x v) := by
    simpa [second,smul_eq_mul] using he
  have dc (t : ℝ) (A : E →L[ℝ] ℝ) : (t • A) v = t * A v := rfl
  rw [h₁,wave,dc,ContinuousLinearMap.integral_apply
    (wave_int (eval_int h.grad v) weight_kernel.diff.smooth.continuous
      weight_kernel.diff.compact _ _)]
  simp_rw [dc,weight_direction,mul_assoc r⁻¹,mul_comm (G _ v),integral_const_mul]
  ring

omit [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem laplace (h : Weak μ Ω u G F) (hr : 0 < r)
    (hi : closedBall x (2*r) ⊆ Ω)
    (b : OrthonormalBasis (Fin dim) ℝ E) :
    ∑ i, second μ G r x (b i) (b i) = avg μ F r x := by
  have h₀ := weight_test hr ((closedBall_subset_closedBall
    (show r ≤ 2*r by linarith)).trans hi)
  simp_rw [diagonal h hr hi,← Finset.mul_sum,h.poisson _ h₀ b]
  simp [avg,smul_eq_mul,mul_comm (F _)]

end NonLocalLib.Application.G8.Interior
