module

public import NonLocalLib.Application.C9RotationDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite real exponents, moments and limiting inequalities
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average


def moment (r : ℝ) (f : X → ℝ) := ∫ x, ‖f x‖ ^ r
def size (r : ℝ) (f : X → ℝ) := (eLpNorm f (ENNReal.ofReal r) volume).toReal
abbrev InP (r : ℝ) (f : X → ℝ) := MemLp f (ENNReal.ofReal r) volume

theorem mem_iff (hr : 0 < r) (hf : AEStronglyMeasurable f volume) :
    InP r f ↔ Integrable (fun x => ‖f x‖ ^ r) := by
  simpa only [ENNReal.toReal_ofReal hr.le] using
    (integrable_norm_rpow_iff hf (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).symm

theorem moment_nn (r : ℝ) (f : X → ℝ) : 0 ≤ moment r f :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

theorem size_nn (r : ℝ) (f : X → ℝ) : 0 ≤ size r f := ENNReal.toReal_nonneg

theorem size_moment (hr : 0 < r) (hf : InP r f) : size r f = moment r f ^ r⁻¹ := by
  rw [size,hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg (moment_nn r f) _)

theorem moment_size (hr : 0 < r) (hf : InP r f) : moment r f = size r f ^ r := by
  rw [size_moment hr hf,Real.rpow_inv_rpow (moment_nn _ _) hr.ne']

theorem moment_limit {F : ℕ → Field n} {U : Field n} (hr : 0 < r)
    (h : Tendsto F atTop (𝓝 U)) (hi : ∀ k, InP r (F k)) (hb : ∀ k, moment r (F k) ≤ C) :
    InP r U ∧ moment r U ≤ C := by
  have hC := (moment_nn _ _).trans (hb 0)
  obtain ⟨σ,_,he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have h0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have he' : eLpNorm U (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (C^r⁻¹) := by
    refine Lp.eLpNorm_le_of_ae_tendsto ?_ (fun k => (Lp.memLp (F (σ k))).aestronglyMeasurable)
      (Lp.memLp U).aestronglyMeasurable he
    filter_upwards with i
    rw [(hi _).eLpNorm_eq_integral_rpow_norm h0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (moment_nn _ _) (hb _) (by positivity))
  have hu := (memLp_iff_eLpNorm_of_ne_zero h0).mpr (he'.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hu,?_⟩
  have hh : size r U ≤ C^r⁻¹ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top he').trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hC _))
  rw [moment_size hr hu]
  exact (Real.rpow_le_rpow (size_nn _ _) hh hr.le).trans_eq (Real.rpow_inv_rpow hC hr.ne')

def Strong (T : Field n →L[ℝ] Field n) (r C : ℝ) : Prop :=
  ∀ U : Field n, InP r U → InP r (T U) ∧ moment r (T U) ≤ C * moment r U

end NonLocalLib.Application.C9.Rotation
