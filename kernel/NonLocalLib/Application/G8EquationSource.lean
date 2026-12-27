module

public import NonLocalLib.Application.G8EquationDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability of the distributional source on punctured subregions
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

def forcing (U : Set E) (G : E → E →L[ℝ] ℝ) (W : E → ℝ) : E → ℝ :=
  U.indicator (fun y => G y (drift W y))

omit [μ.IsAddHaarMeasure] in
theorem forcing_integrable (hU : IsOpen U) (hg : Integrable G μ)
    (hc : ContinuousOn (drift W) U) (hK : ∀ y ∈ U, ‖drift W y‖ ≤ K) :
    Integrable (forcing U G W) μ := by
  rw [forcing,integrable_indicator_iff hU.measurableSet]
  have hm : AEStronglyMeasurable (fun y => G y (drift W y)) (μ.restrict U) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.restrict.prodMk (hc.aestronglyMeasurable hU.measurableSet))
  refine (hg.restrict.norm.mul_const K).mono' hm ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
  exact ((G y).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK y hy) (norm_nonneg _))

omit [MeasurableSpace E] [BorelSpace E] in
theorem pointwise (hi : U ⊆ Ω) (hU : IsOpen U) (h : Test U ψ)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 1 W x ∧ 0 < W x)
    (B : OrthonormalBasis (Fin dim) ℝ E) (H : E → E →L[ℝ] ℝ)
    (he : EqOn G H Ω) (x : E) :
    (∑ i, directional ψ (B i) x * G x (B i)) + ψ x * forcing U G W x =
      W x * H x (J (fderiv ℝ (ψ / W) x)) := by
  by_cases hx : x ∈ U
  · rw [forcing,indicator_of_mem hx,mul_comm (ψ x),expand_drift hU hx h hw,he (hi hx)]
  rw [zero_outside h hx,vanishing hx h hw]
  simp [fun i => zero_outside (h.diff (B i)) hx]

end NonLocalLib.Application.G8.WeightedEq
