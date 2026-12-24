module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# S15 · Positive averaging on a periodic cell

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), pp. 618–620.
https://doi.org/10.1093/imanum/dry011

Haar measure has total mass one. An original periodic density is expressed
relative to this measure, preserving its original mass. The operator uses
the normalization of Section 4.1. All inputs for pointwise pairing are
continuous.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Periodic
open MeasureTheory Set Filter Topology

open UnitAddTorus
open scoped ENNReal

local instance cellHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Cell (d : ℕ) := UnitAddTorus (Fin d)
abbrev Field (d : ℕ) := C(Cell d, ℝ)
abbrev law (d : ℕ) : Measure (Cell d) := volume

variable {d : ℕ} {p q : Cell d → ℝ}

def mix (p q : Cell d → ℝ) : Cell d → ℝ :=
  convolution p q (ContinuousLinearMap.mul ℝ ℝ) (law d)

lemma mix_apply (p q : Cell d → ℝ) (x : Cell d) :
    mix p q x = ∫ t, p t * q (x-t) ∂law d := rfl

lemma mix_continuous (hp : Integrable p (law d)) (hq : Continuous q) :
    Continuous (mix p q) :=
  (HasCompactSupport.of_compactSpace q).continuous_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hp.locallyIntegrable hq

lemma mix_integrable (hp : Integrable p (law d)) (hq : Continuous q) (x : Cell d) :
    Integrable (fun t => p t * q (x-t)) (law d) :=
  (HasCompactSupport.of_compactSpace q).convolutionExists_right
    (ContinuousLinearMap.mul ℝ ℝ) hp.locallyIntegrable hq x

lemma mix_assoc (hp : Integrable p (law d)) (hq : Integrable q (law d))
    (f : Field d) (x : Cell d) :
    mix (mix p q) f x = mix p (mix q f) x := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hg := mix_continuous hq.norm f.continuous.norm
  exact convolution_assoc L L L L (fun a b c => mul_assoc a b c)
    hp.aestronglyMeasurable hq.aestronglyMeasurable f.continuous.aestronglyMeasurable
    (hp.ae_convolution_exists L hq)
    (Filter.Eventually.of_forall (fun y => mix_integrable hq.norm f.continuous.norm y))
    (mix_integrable hp.norm hg x)

lemma field_integrable (f : Field d) : Integrable f (law d) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def mean (f : Field d) : ℝ := ∫ x, f x ∂law d

/-- A nonnegative, even, integrable periodic density of positive mass.
There is no continuity or strict lower bound hypothesis on the density. -/
structure Kernel (d : ℕ) where
  density : Cell d → ℝ
  measurable : Measurable density
  integrable : Integrable density (law d)
  nonnegative : ∀ t, 0 ≤ density t
  even : ∀ t, density (-t) = density t
  mass_pos : 0 < ∫ t, density t ∂law d

namespace Kernel

variable (k : Kernel d)

def mass : ℝ := ∫ t, k.density t ∂law d
def normalized (t : Cell d) : ℝ := k.density t / k.mass

lemma positive : 0 < k.mass := k.mass_pos

lemma integral_one : (∫ t, k.normalized t ∂law d) = 1 := by
  unfold normalized
  rw [integral_div]
  exact div_self k.positive.ne'

lemma normal_integrable : Integrable k.normalized (law d) :=
  k.integrable.div_const _

lemma normal_nonneg (t : Cell d) : 0 ≤ k.normalized t :=
  div_nonneg (k.nonnegative _) k.positive.le

lemma normal_even (t : Cell d) : k.normalized (-t) = k.normalized t := by
  rw [normalized, normalized, k.even]

end Kernel

lemma mix_add (hp : Integrable p (law d)) (f g : Field d) (x : Cell d) :
    mix p (f + g : Field d) x = mix p f x + mix p g x := by
  simp only [mix_apply, add_apply, mul_add]
  exact integral_add (mix_integrable hp f.continuous x) (mix_integrable hp g.continuous x)

lemma mix_smul (p : Cell d → ℝ) (r : ℝ) (f : Field d) (x : Cell d) :
    mix p (r • f : Field d) x = r * mix p f x := by
  simp only [mix_apply, smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_left_comm _ _ _)

lemma mix_nonneg (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t) (x : Cell d) :
    0 ≤ mix p q x := integral_nonneg fun _ => mul_nonneg (hp _) (hq _)

def average : Field d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := mean
       map_add' := fun f g => integral_add (field_integrable f) (field_integrable g)
       map_smul' := fun r f => integral_const_mul r f } : Field d →ₗ[ℝ] ℝ) 1 (by
       intro f
       change ‖∫ x, f x ∂law d‖ ≤ 1 * ‖f‖
       refine (norm_integral_le_integral_norm _).trans ?_
       have h := integral_mono (field_integrable f).norm
         (integrable_const (‖f‖)) (fun x => f.norm_coe_le_norm x)
       simpa using h)

def constant : ℝ →L[ℝ] Field d :=
  LinearMap.mkContinuous
    ({ toFun := ContinuousMap.const (Cell d)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : ℝ →ₗ[ℝ] Field d) 1 (by
       intro c
       rw [one_mul]
       exact ((ContinuousMap.const (Cell d) c).norm_le (norm_nonneg c)).mpr fun _ => le_rfl)

@[simp] lemma constant_apply (c : ℝ) (x : Cell d) : constant c x = c := rfl

@[simp] lemma average_constant (c : ℝ) : average (constant c : Field d) = c := by
  change (∫ _ : Cell d, c ∂law d) = c
  simp

namespace Kernel

variable (k : Kernel d)

lemma mix_const (c : ℝ) (x : Cell d) : mix k.normalized (constant c) x = c := by
  simp only [mix_apply, constant_apply, integral_mul_const, k.integral_one, one_mul]

lemma mix_bound (f : Field d) (x : Cell d) : ‖mix k.normalized f x‖ ≤ ‖f‖ := by
  rw [mix_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (mix_integrable k.normal_integrable f.continuous x).norm
    (k.normal_integrable.mul_const ‖f‖) (fun t => ?_)).trans ?_
  · dsimp
    rw [abs_mul, abs_of_nonneg (k.normal_nonneg _)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (k.normal_nonneg _)
  · rw [integral_mul_const, k.integral_one, one_mul]

def step : Field d →L[ℝ] Field d :=
  LinearMap.mkContinuous
    ({ toFun := fun f => ⟨mix k.normalized f, mix_continuous k.normal_integrable f.continuous⟩
       map_add' := fun f g => ContinuousMap.ext (mix_add k.normal_integrable f g)
       map_smul' := fun r f => ContinuousMap.ext (mix_smul _ r f) } :
         Field d →ₗ[ℝ] Field d) 1 (by
       intro f
       rw [one_mul]
       exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr (k.mix_bound f))

lemma step_apply (f : Field d) (x : Cell d) :
    k.step f x = ∫ t, k.normalized t * f (x-t) ∂law d := rfl

lemma step_nonneg {f : Field d} (hf : ∀ x, 0 ≤ f x) (x : Cell d) : 0 ≤ k.step f x :=
  mix_nonneg k.normal_nonneg hf x

lemma step_mono {f g : Field d} (h : ∀ x, f x ≤ g x) (x : Cell d) :
    k.step f x ≤ k.step g x :=
  integral_mono (mix_integrable k.normal_integrable f.continuous x)
    (mix_integrable k.normal_integrable g.continuous x)
    (fun t => mul_le_mul_of_nonneg_left (h _) (k.normal_nonneg t))

@[simp] lemma step_constant (c : ℝ) : k.step (constant c) = constant c :=
  ContinuousMap.ext (k.mix_const c)

@[simp] lemma average_step (f : Field d) : average (k.step f) = average f := by
  change (∫ x, convolution k.normalized f (ContinuousLinearMap.mul ℝ ℝ) (law d) x ∂law d) =
    ∫ x, f x ∂law d
  rw [integral_convolution _ k.normal_integrable (field_integrable f), k.integral_one]
  exact one_mul _

lemma step_bound (f : Field d) : ‖k.step f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr (k.mix_bound f)

#print axioms step_bound
#print axioms average_step

end Kernel
end NonLocalLib.Application.S15.Periodic
