module

public import NonLocalLib.Application.F5ScaleMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dilation law at the cutoff radius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


theorem cut_scale (ha : 0 < a) (s t : ℝ) (y : X) :
    cut s (a*t) (a • y) = a ^ power n s * cut s t y := by
  simp only [cut,norm_smul,Real.norm_of_nonneg ha.le,mul_le_mul_iff_right₀ ha]
  split
  · exact Real.mul_rpow ha.le (norm_nonneg _)
  exact (mul_zero _).symm

theorem value_scale (ha : 0 < a) (s t : ℝ) (E : Set X) :
    truncated s (a*t) (a • E) 0 = a^(-s) * truncated s t E 0 := by
  let f := fun z : X => Curvature.phase (a • E) z * cut s (a*t) (z-0)
  have h := (vol).integral_comp_smul_of_nonneg f a (hR:=ha.le)
  have eq : (fun z => f (a • z)) = fun z =>
      a ^ power n s * (Curvature.phase E z * cut s t (z-0)) := by
    ext z
    simp only [f,sub_zero,cut_scale ha,Curvature.phase,smul_mem_smul_set_iff₀ ha.ne']
    ring
  rw [eq,integral_const_mul,smul_eq_mul] at h
  have hn : Module.finrank ℝ X = n := by simp [Space]
  rw [hn] at h
  have hh : a ^ power n s = (a^n)⁻¹ * a^(-s) := by
    rw [← Real.rpow_natCast a n,← Real.rpow_neg ha.le,← Real.rpow_add ha,power,sub_eq_add_neg]
  rw [hh,mul_assoc] at h
  exact mul_left_cancel₀ (by positivity : (a^n)⁻¹ ≠ 0) h.symm

end NonLocalLib.Application.F5.FlatScale
