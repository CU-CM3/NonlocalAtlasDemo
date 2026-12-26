module

public import NonLocalLib.Application.G8MinimumCollars
public import NonLocalLib.Application.G8MinimumCharts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The parametrization includes every field of finite weighted energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

variable {γ ρ : E → ℝ} {a b s : ℝ}
    {ι : Type*} [Fintype ι] {p : ι → E}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m

def admissible (μ : Measure E) (Ω : Set E) (γ : E → ℝ)
    (x : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)) :=
  x ∈ hPairs (μ.restrict Ω) ∧ IntegrableOn (fun t => γ t * ‖x.2 t‖^2) Ω μ

def objective (μ : Measure E) (Ω : Set E) (γ ρ : E → ℝ)
    (x : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)) :=
  (∫ t in Ω, γ t * ‖x.2 t‖^2 * ρ t ^ 2 ∂μ) / 2

namespace Densities
variable (D : Densities μ Ω γ ρ)

def unpack (x : D.scale.graph) : 𝓥 × 𝓓 := (x.val.1, D.scale.gradient x.val.2)

theorem energy (x : D.scale.graph) : D.scale.cost x = objective μ Ω γ ρ (D.unpack x) := by
  rw [D.scale.cost_formula,objective]
  congr 1
  apply integral_congr_ae
  filter_upwards [D.identity] with t ht
  change D.scale.γ t * ‖D.scale.gradient x.val.2 t‖ ^ 2 =
    γ t * ‖D.scale.gradient x.val.2 t‖ ^ 2 * ρ t ^ 2
  rw [ht]
  ring

theorem finite (x : D.scale.graph) : admissible μ Ω γ (D.unpack x) := by
  let g := D.scale.gradient x.val.2
  refine ⟨x.property,?_⟩
  have hi := (D.scale.weighted x.property).integrable
  have hm : AEStronglyMeasurable (fun t => γ t * ‖g t‖^2) m :=
    D.measurable.mul ((Lp.stronglyMeasurable g).norm.pow 2).aestronglyMeasurable
  apply (hi.const_mul ((D.lo^2)⁻¹)).mono' hm
  filter_upwards [D.positive,D.base] with t ht hγ
  change ‖γ t * ‖g t‖^2‖ ≤ (D.lo^2)⁻¹ * (D.scale.γ t * ‖g t‖^2)
  rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hγ) (sq_nonneg _)),
    le_inv_mul_iff₀ (pow_pos D.pos 2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

theorem covers {y : 𝓥 × 𝓓} (h : admissible μ Ω γ y) :
    ∃ x : D.scale.graph, D.unpack x = y := by
  let A := (InnerProductSpace.toDual ℝ E).symm
  let f := fun t => D.scale.w t • A (y.2 t)
  have hf : AEStronglyMeasurable f m :=
    D.scale.meas.smul ((A.continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable y.2)).aestronglyMeasurable)
  have hI : Integrable (fun t => ‖f t‖ ^ 2) m := by
    apply (h.2.const_mul (D.hi^2)).mono'
      ((hf.norm.mul hf.norm).congr (Eventually.of_forall fun _ => (sq _).symm))
    filter_upwards [D.base,D.identity,D.bounds] with t ht hw hρ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    unfold f
    rw [norm_smul,LinearIsometryEquiv.norm_map,mul_pow,Real.norm_eq_abs,sq_abs]
    change D.scale.γ t * ‖y.2 t‖^2 ≤ D.hi^2 * (γ t * ‖y.2 t‖^2)
    rw [hw,mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (D.pos.le.trans hρ.1) hρ.2 _)
      (mul_nonneg (zero_le_one.trans ht) (sq_nonneg _))
  have hF : MemLp f 2 m := (memLp_two_iff_integrable_sq_norm hf).mpr hI
  let F := hF.toLp f
  have he : D.scale.gradient F = y.2 := by
    apply Lp.ext
    have he' : ⇑F =ᵐ[m] f := hF.coeFn_toLp
    filter_upwards [D.scale.coe F,he',D.scale.bound] with t hx hy h'
    rw [hx,hy]
    unfold f A
    rw [map_smul,LinearIsometryEquiv.apply_symm_apply,inv_smul_smul₀ (D.scale.pos.trans_le h').ne']
  have hh : (y.1,F) ∈ D.scale.graph := by
    change (y.1,D.scale.gradient F) ∈ hPairs m
    rw [he]
    exact h.1
  exact ⟨⟨(y.1,F),hh⟩,Prod.ext rfl he⟩

end Densities

end NonLocalLib.Application.G8.Balls.Variational
