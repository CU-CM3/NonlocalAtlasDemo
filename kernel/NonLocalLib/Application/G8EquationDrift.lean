module

public import NonLocalLib.Application.G8EquationTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expansion of the first variation after dividing by the weight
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
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E} {g : ι → ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
variable {f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)}

local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

def weight (γ ρ : E → ℝ) (x : E) : ℝ := γ x * ρ x ^ 2

def drift (W : E → ℝ) (x : E) : E := -(W x)⁻¹ • J (fderiv ℝ W x)

omit [MeasurableSpace E] [BorelSpace E] in
theorem contraction (B : OrthonormalBasis (Fin dim) ℝ E) (D H : E →L[ℝ] ℝ) :
    (∑ i, D (B i) * H (B i)) = H (J D) := by
  have h := congrArg H (B.sum_repr (J D))
  have he (i) : ⟪B i,J D⟫ = D (B i) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  simpa only [map_sum,map_smul,smul_eq_mul,OrthonormalBasis.repr_apply_apply,he] using h

omit [MeasurableSpace E] [BorelSpace E] in
theorem expand_drift (hU : IsOpen U) (hx : x ∈ U) (h : Test U ψ)
    (hw : ∀ y ∈ U, ContDiffAt ℝ 1 W y ∧ 0 < W y)
    (B : OrthonormalBasis (Fin dim) ℝ E) (H : E →L[ℝ] ℝ) :
    (∑ i, directional ψ (B i) x * H (B i)) + H (drift W x) * ψ x =
      W x * H (J (fderiv ℝ (ψ / W) x)) := by
  have ht := (divide_test h hw).1.differentiable (by simp) x
  have he : ψ =ᶠ[𝓝 x] W * (ψ / W) := by
    filter_upwards [hU.eventually_mem hx] with y hy
    simp only [Pi.mul_apply,Pi.div_apply]
    field_simp [(hw y hy).2.ne']
  have hd := ((hw x hx).1.differentiableAt (by simp)).hasFDerivAt.mul ht.hasFDerivAt
  unfold directional
  rw [contraction,he.fderiv_eq,hd.fderiv]
  simp only [drift,map_add,map_smul,smul_eq_mul,Pi.div_apply]
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem vanishing (hn : x ∉ U) (h : Test U ψ)
    (hw : ∀ y ∈ U, ContDiffAt ℝ 1 W y ∧ 0 < W y) :
    fderiv ℝ (ψ / W) x = 0 := by
  by_contra hne
  exact hn ((divide_test h hw).2 (tsupport_fderiv_subset ℝ (subset_closure hne)))

end NonLocalLib.Application.G8.WeightedEq
