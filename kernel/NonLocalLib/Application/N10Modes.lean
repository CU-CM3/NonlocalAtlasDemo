module

public import NonLocalLib.Application.N10Diagonal
public import NonLocalLib.Kernel.Resolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact integration of the shifted spectral response in (9.9).
Use the positive scalar normalization instead of assuming a rule
for a finite quadrature equals an improper integral. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NonLocalLib.Kernel.Resolvent
namespace NonLocalLib.Application.N10

lemma normalized {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    1-s ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩

lemma scalar_mem {s a : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ha : 0 < a) :
    IntegrableOn (weighted (1-s) (scalar a)) (Ioi 0) := by
  have sm : StronglyMeasurable (scalar a) :=
    (measurable_const.div (measurable_const.add (measurable_id.pow_const 2))).stronglyMeasurable
  apply NonLocalLib.Kernel.Resolvent.integrable (normalized hs) sm (M := max 1 a)
  · intro t _
    rw [scalar,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact ((div_le_one (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _))).trans
      (le_max_left _ _)
  · intro t h
    have p := zero_lt_one.trans h
    rw [scalar,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (div_le_div_of_nonneg_left ha.le (sq_pos_of_pos p) (le_add_of_nonneg_left ha.le)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

lemma mode {s k : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (x : ℝ) :
    let f := fun t : ℝ => t^(-1-2*s) * (t^2*k/(1+t^2*k)*x)
    IntegrableOn f (Ioi 0) ∧
      (constant (1-s))⁻¹ * (∫ t in Ioi 0, f t) = k^s * x := by
  intro f
  have cp := constant_pos (normalized hs)
  have h : f =ᵐ[volume.restrict (Ioi 0)] fun t =>
      weighted (1-s) (scalar k⁻¹) t * (k*x) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi)] with t ht
    have pt : 0 < t := ht
    have shift : t ^ (2*(1-s)-1) = t^(-1-2*s) * t^2 := by
      rw [show 2*(1-s)-1 = (-1-2*s)+ (2:ℝ) by ring,Real.rpow_add pt,Real.rpow_two]
    dsimp only [f,weighted,scalar,smul_eq_mul]
    rw [shift]
    have a : 0 < k⁻¹ + t^2 := by positivity
    have b : 0 < 1+t^2*k := by positivity
    field_simp
  refine ⟨((scalar_mem hs (inv_pos.mpr hk)).mul_const (k*x)).congr h.symm,?_⟩
  rw [integral_congr_ae h,integral_mul_const,scalar_integral (1-s) (inv_pos.mpr hk),
    Real.inv_rpow hk.le,Real.rpow_sub hk,Real.rpow_one]
  have p := Real.rpow_pos_of_pos hk s
  field_simp

end NonLocalLib.Application.N10
