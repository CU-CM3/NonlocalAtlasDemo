module

public import NonLocalLib.Application.S15GreenEquation
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# S15 · Continuous tests detect the L¹ norm

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), pp. 618–620.
https://doi.org/10.1093/imanum/dry011

For a genuine L¹ density, approximate the sign of a continuous L¹
approximant by bounded continuous functions. This passes a uniform
dual bound to the L¹ norm.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Periodic
open MeasureTheory Set Filter Topology

open UnitAddTorus
open scoped ENNReal

local instance cellHaarEquation : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

namespace Kernel

variable (k : Kernel d)

lemma soft_bound {ε : ℝ} (he : 0 < ε) (b : ℝ) : |b / (|b|+ε)| ≤ 1 := by
  have h := add_pos_of_nonneg_of_pos (abs_nonneg b) he
  rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
  exact le_add_of_nonneg_right he.le

lemma soft_test {ε : ℝ} (he : 0 < ε) (a b : ℝ) :
    ‖a‖ ≤ a * (b / (|b|+ε)) + ε + 2 * ‖a-b‖ := by
  have h := add_pos_of_nonneg_of_pos (abs_nonneg b) he
  have hu : |b| - ε ≤ b * (b / (|b|+ε)) := by
    rw [← mul_div_assoc, le_div_iff₀ h]
    nlinarith [sq_abs b, sq_nonneg ε]
  have hv : (b-a) * (b / (|b|+ε)) ≤ |a-b| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm b a]
    exact mul_le_of_le_one_right (abs_nonneg _) (soft_bound he b)
  have hw : |a| ≤ |a-b| + |b| := by simpa using abs_add_le (a-b) b
  simp only [Real.norm_eq_abs]
  linarith

lemma integrable_test {p : Cell d → ℝ} (hp : Integrable p (law d)) (f : Field d) :
    Integrable (fun t => p t * f t) (law d) :=
  hp.mul_bdd f.continuous.aestronglyMeasurable (Eventually.of_forall f.norm_coe_le_norm)

lemma detect_norm {p : Cell d → ℝ} (hp : Integrable p (law d)) {B : ℝ}
    (h : ∀ f : Field d, ‖f‖ ≤ 1 → (∫ t, p t * f t ∂law d) ≤ B) :
    (∫ t, ‖p t‖ ∂law d) ≤ B := by
  by_contra! hf
  let ε := ((∫ t, ‖p t‖ ∂law d) - B) / 4
  have he : 0 < ε := div_pos (sub_pos.mpr hf) (by norm_num)
  obtain ⟨q, _, hq, hc, hi⟩ := hp.exists_hasCompactSupport_integral_sub_le he
  let f : Field d := ⟨fun t => q t / (|q t| + ε),
    hc.div (hc.abs.add continuous_const) (fun t =>
      (add_pos_of_nonneg_of_pos (abs_nonneg _) he).ne')⟩
  have hb := h f ((f.norm_le zero_le_one).mpr fun t => soft_bound he (q t))
  have ht := integrable_test hp f
  have hr : Integrable (fun t => ‖p t - q t‖) (law d) := (hp.sub hi).norm
  have hcst : Integrable (fun _ : Cell d => ε) (law d) := integrable_const _
  have ht' : Integrable (fun t => p t * f t + ε) (law d) := ht.add hcst
  have hl := integral_mono hp.norm
    (ht'.add (hr.const_mul 2)) (fun t => soft_test he (p t) (q t))
  simp only [Pi.add_apply] at hl
  rw [integral_add (ht') (hr.const_mul 2), integral_add ht hcst,
    integral_const_mul, integral_const] at hl
  simp only [probReal_univ, one_smul] at hl
  dsimp only [ε] at hl hq
  linarith

#print axioms detect_norm

abbrev LOne (d : ℕ) := Lp ℝ 1 (law d)

def test (f : Field d) : LOne d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun p => ∫ t, p t * f t ∂law d
       map_add' := by
         intro p q
         rw [← integral_add (integrable_test (L1.integrable_coeFn p) f)
           (integrable_test (L1.integrable_coeFn q) f)]
         refine integral_congr_ae ?_
         filter_upwards [Lp.coeFn_add p q] with x hx
         rw [hx, Pi.add_apply, add_mul]
       map_smul' := by
         intro c p
         change (∫ t, (c • p) t * f t ∂law d) = c * ∫ t, p t * f t ∂law d
         rw [← integral_const_mul]
         refine integral_congr_ae ?_
         filter_upwards [Lp.coeFn_smul c p] with x hx
         rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] } : LOne d →ₗ[ℝ] ℝ)
    ‖f‖ (by
      intro p
      change ‖∫ t, p t * f t ∂law d‖ ≤ ‖f‖ * ‖p‖
      rw [L1.norm_eq_integral_norm, mul_comm, ← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono (integrable_test (L1.integrable_coeFn p) f).norm
        ((L1.integrable_coeFn p).norm.mul_const _) ?_
      intro t
      exact (norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (norm_nonneg _)))

lemma test_apply (f : Field d) (p : LOne d) :
    test f p = ∫ t, p t * f t ∂law d := rfl

def reflect (y : Cell d) (f : Field d) : Field d :=
  ⟨fun t => f (y-t), f.continuous.comp (continuous_const.sub continuous_id)⟩

lemma reflect_apply (y : Cell d) (f : Field d) (t : Cell d) :
    reflect y f t = f (y-t) := rfl

lemma reflect_reflect (y : Cell d) (f : Field d) : reflect y (reflect y f) = f := by
  ext t
  rw [reflect_apply, reflect_apply, sub_sub_cancel]

lemma reflect_bound (y : Cell d) (f : Field d) : ‖reflect y f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => f.norm_coe_le_norm _

#print axioms test_apply

end Kernel
end NonLocalLib.Application.S15.Periodic
