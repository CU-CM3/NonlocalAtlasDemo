module

public import NonLocalLib.Application.N11DiagonalOverlap
public import NonLocalLib.Kernel.FractionalSymbol
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · Passing from squared translations to the diagonal energy

Use a linear translation bound for a piecewise affine function with
possible jumps below s=1/2. Use a quadratic one for continuous Lipschitz
extensions up to order one. The radius is local to each vertex.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Set
open NonLocalLib.Kernel.Fractional

variable {d q : ℕ} {t h : ℝ}

def profile (q : ℕ) (r : ℝ) := if r ≤ 1 then r^q else 1

def template (d q : ℕ) (t : ℝ) (z : Space d) := weight t z * profile q ‖z‖

def costShift (d q : ℕ) (t : ℝ) := ∫ z, template d q t z

def admissible (q : ℕ) (t : ℝ) := 0 < t ∧ (q = 1 ∧ t < 1 ∨ q = 2 ∧ t < 2)

theorem profile_pos (q : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ profile q r := by
  unfold profile
  split <;> positivity

theorem template_pos (d q : ℕ) (t : ℝ) (z : Space d) : 0 ≤ template d q t z :=
  mul_nonneg (weight_nonneg ..) (profile_pos q (norm_nonneg _))

theorem template_integrable [NeZero d] (ht : admissible q t) :
    Integrable (template d q t) volume := by
  obtain ⟨hp,⟨rfl,h⟩|⟨rfl,h⟩⟩ := ht
  · have hi := majorant_integrable (μ:=(volume : Measure (Space d))) hp h 1 1 (1/2)
    refine hi.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [majorant,template,weight,profile,pow_one,one_mul]
    rw [show (2:ℝ) * (1/2) = 1 by norm_num,mul_comm]
  have hm : Measurable (fun z : Space d => profile 2 ‖z‖) := by
    unfold profile
    exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (by fun_prop) measurable_const
  have hi := quadratic_integrable (half_pos hp) (by linarith : t/2 < 1)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1) hm.aestronglyMeasurable
    (fun z hz => by simp [profile,hz]) (fun z hz => by simp [profile,hz.not_ge])
  rw [show 2*(t/2)=t by ring] at hi
  exact hi

/-- Scaling of a unit translation profile. -/
theorem rescale_template (d q : ℕ) (t : ℝ) (hh : 0 < h) (z : Space d) :
    weight t z * (h^d * profile q (‖z‖/h)) =
      h^(-t) * template d q t (h⁻¹ • z) := by
  unfold template weight
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
    mul_rpow (by positivity) (norm_nonneg _),inv_rpow hh.le,← rpow_neg hh.le,
    finrank_euclideanSpace_fin,div_eq_inv_mul ‖z‖]
  have he : h^(-t) * h^(-(-(d:ℝ)-t)) = h^d := by
    rw [← rpow_add hh,show -t + -(-(d:ℝ)-t) = d by ring,rpow_natCast]
  rw [← he]
  ring

def radialCost (d q : ℕ) (t h C : ℝ) (z : Space d) :=
  (h^(-t) * template d q t (h⁻¹ • z)) * C

theorem scale_total (d q : ℕ) (t C : ℝ) (hh : 0 < h) :
    (∫ z, radialCost d q t h C z) = (C * costShift d q t) * h^((d:ℝ)-t) := by
  unfold radialCost
  rw [integral_mul_const,integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (template d q t) hh.le,smul_eq_mul,
    finrank_euclideanSpace_fin,sub_eq_add_neg,rpow_add hh,rpow_natCast,costShift]
  ring

#print axioms template_integrable
#print axioms scale_total
end NonLocalLib.Application.N11.Critical
