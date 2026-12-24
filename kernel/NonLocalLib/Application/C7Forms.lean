module

public import NonLocalLib.Application.C7Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Projected bonds and bounded variational forms
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7Forms
open MeasureTheory Set Filter NonLocalLib.Application.C7Graph NonLocalLib.Application.C7Comparison
open NonLocalLib.Kernel.Variational
open scoped RealInnerProductSpace ENNReal

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : Data E V} {C D : ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp V 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

variable (h : Comparison d C D)

def line (h : Comparison d C D) : d.space →L[ℝ] Y := by
  choose F hF hf using h.weighted
  refine LinearMap.mkContinuous
    ({toFun := F, map_add' := ?_, map_smul' := ?_} : d.space →ₗ[ℝ] Y) C hf
  · intro u v
    refine Lp.ext ((hF _).trans ?_)
    rw [map_add]
    refine (d.grad_congr _ (Lp.coeFn_add _ _)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [hF u,hF v] with z hz hz'
    simp only [Pi.add_apply, hz, hz', Data.grad, Data.inc, add_sub_add_comm,
      inner_add_left, mul_add]
  intro c u
  change F (c • u) = c • F u
  refine Lp.ext ((hF _).trans ?_)
  rw [map_smul]
  refine (d.grad_congr _ (Lp.coeFn_smul _ _)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  filter_upwards [hF u] with z hz
  simp only [Pi.smul_apply, hz, Data.grad, Data.inc, ← smul_sub, real_inner_smul_left, smul_eq_mul]
  ring

theorem line_ae (u : d.space) :
    ⇑(line h u) =ᵐ[ν] d.grad d.t (d.state u) := (h.weighted u).choose_spec.1

theorem line_bound (u : d.space) : ‖line h u‖ ≤ C * ‖u‖ := (h.weighted u).choose_spec.2

def projection (h : Comparison d C D) : X →L[ℝ] Y := by
  choose F hF hf using h.mapped
  refine LinearMap.mkContinuous
    ({toFun := F, map_add' := ?_, map_smul' := ?_} : X →ₗ[ℝ] Y) D hf
  · intro u v
    refine Lp.ext ((hF _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm))
    filter_upwards [hF u,hF v,Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add u v)]
      with z hz hz' he
    simp only [Pi.add_apply,hz,hz',test,he,inner_add_left,mul_add]
  intro c u
  change F (c • u) = c • F u
  refine Lp.ext ((hF _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm))
  filter_upwards [hF u,Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c u)] with z hz he
  simp only [Pi.smul_apply,hz,test,he,real_inner_smul_left,smul_eq_mul]
  ring

theorem projection_ae (u : X) :
    ⇑(projection h u) =ᵐ[ν] test d u := (h.mapped u).choose_spec.1

theorem projection_bound (u : X) : ‖projection h u‖ ≤ D * ‖u‖ := (h.mapped u).choose_spec.2

def form (h : Comparison d C D) : d.space →L[ℝ] StrongDual ℝ d.space :=
  (1/2:ℝ) • (pivotLoad d.field).comp d.field +
    (pivotLoad ((projection h).comp d.state)).comp (line h)

theorem form_apply (u v : d.space) :
    form h u v = (1/2:ℝ)*⟪d.field u,d.field v⟫ +
      ⟪line h u,projection h (d.state v)⟫ := by
  rfl

theorem lower (u : d.space) :
    1/4 * ‖u‖^2 - ((C*D)^2 + 1/2) * ‖d.state u‖^2 ≤ form h u u := by
  have hx := abs_real_inner_le_norm (line h u) (projection h (d.state u))
  have hb := hx.trans (mul_le_mul (line_bound h u) (projection_bound h _) (norm_nonneg _)
    (mul_nonneg h.pos₁ (norm_nonneg _)))
  rw [form_apply, real_inner_self_eq_norm_sq]
  nlinarith only [(abs_le.mp hb).1, d.norm_eq u, sq_nonneg (‖u‖/2 - C*D*‖d.state u‖)]

def skew (d : Data E V) (u v : E → V) (z : E × E) :=
  d.a z * d.inc u z * ⟪v z.1,d.e z⟫

def elastic (d : Data E V) (u v : E → V) (z : E × E) :=
  d.k z * d.inc u z * d.inc v z

theorem skew_eq (u v : d.space) :
    (fun z => ⟪line h u z,projection h (d.state v) z⟫) =ᵐ[ν]
      skew d (d.state u) (d.state v) := by
  filter_upwards [line_ae h u, projection_ae h (d.state v), h.compatible]
    with z h₁ h₂ hk
  rw [h₁,h₂,Real.inner_apply]
  unfold skew Data.grad test ratio
  by_cases hz : d.t z = 0
  · simp [hz,hk hz]
  have hn := Real.sqrt_ne_zero'.mpr ((h.positive _).lt_of_ne (Ne.symm hz))
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem elastic_eq (hk : ∀ z, 0 ≤ d.k z) (u v : d.space) :
    (fun z => ⟪d.field u z,d.field v z⟫) =ᵐ[ν]
      elastic d (d.state u) (d.state v) := by
  filter_upwards [d.field_eq u,d.field_eq v] with z h₁ h₂
  rw [h₁,h₂,Real.inner_apply]
  unfold elastic Data.grad
  calc
    _ = (Real.sqrt (d.k z))^2 * d.inc (d.state u) z * d.inc (d.state v) z := by ring
    _ = _ := by rw [Real.sq_sqrt (hk z)]

theorem variational (hk : ∀ z, 0 ≤ d.k z) (u v : d.space) :
    form h u v = (1/2:ℝ) * (∫ z, elastic d (d.state u) (d.state v) z ∂ν) +
      ∫ z, skew d (d.state u) (d.state v) z ∂ν := by
  rw [form_apply, L2.inner_def, L2.inner_def, integral_congr_ae (elastic_eq hk u v),
    integral_congr_ae (skew_eq h u v)]

end NonLocalLib.Application.C7Forms
