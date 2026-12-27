module

public import NonLocalLib.Application.C9EmbeddingSource
public import NonLocalLib.Application.C10Translation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact inner and outer power masses in any positive dimension
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Embedding
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Scale Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


variable [NeZero n]

def cuts (a R d : ℝ) : ℝ := if (if 0 < a then d ≤ R else R < d) then d^(a-1) else 0

theorem cuts_integral {R : ℝ} (hR : 0 < R) (ha : a ≠ 0) :
    IntegrableOn (cuts a R) (Ioi 0) ∧ (∫ d in Ioi (0:ℝ), cuts a R d) = R^a/|a| := by
  rcases ha.lt_or_gt with h|h
  · have he : cuts a R = (Ioi R).indicator (fun d : ℝ => d^(a-1)) := by
      funext d
      simp [cuts,indicator,not_lt.mpr h.le]
    rw [he,integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,inter_comm (Ioi R),setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hR.le)]
    refine ⟨integrableOn_Ioi_rpow_of_lt (by linarith) hR,?_⟩
    rw [integral_Ioi_rpow_of_lt (by linarith) hR,sub_add_cancel,abs_of_neg h,div_neg,neg_div]
  have he : cuts a R = (Iic R).indicator (fun d : ℝ => d^(a-1)) := by
    funext d
    simp [cuts,indicator,h]
  rw [he,integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,inter_comm (Iic R),setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic]
  refine ⟨(intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=R)
    (show -1 < a-1 by linarith)).1,?_⟩
  rw [← intervalIntegral.integral_of_le hR.le,integral_rpow (Or.inl (by linarith)),
    sub_add_cancel,Real.zero_rpow ha,sub_zero,abs_of_pos h]

def shell (n : ℕ) (a R d : ℝ) : ℝ :=
  if (if 0 < a then d ≤ R else R < d) then d^(a-(n:ℝ)) else 0

theorem shells {R : ℝ} (hR : 0 < R) (ha : a ≠ 0) :
    Integrable (fun x : X => shell n a R ‖x‖) ∧
    (∫ x : X, shell n a R ‖x‖) = area n * (R^a/|a|) := by
  obtain ⟨hi,he⟩ := cuts_integral hR ha
  let Q := fun d : ℝ => d^(n-1) • shell n a R d
  have hQ : EqOn Q (cuts a R) (Ioi 0) := by
    intro d hd
    simp only [Q,shell,cuts,smul_eq_mul,← Real.rpow_natCast,
      Nat.cast_sub (NeZero.one_le : 1 ≤ n),Nat.cast_one]
    rw [mul_ite,mul_zero,← Real.rpow_add (mem_Ioi.mp hd),
      show (n:ℝ)-1 + (a-n) = a-1 by ring]
  rw [integrable_fun_norm_addHaar volume (f:=shell n a R),
    integral_fun_norm_addHaar volume (shell n a R)]
  simp only [Space,finrank_euclideanSpace_fin]
  refine ⟨hi.congr_fun hQ.symm measurableSet_Ioi,?_⟩
  change n • volume.real (ball (0:X) 1) • (∫ r in Ioi (0:ℝ), Q r) = _
  rw [setIntegral_congr_fun measurableSet_Ioi hQ,he,smul_eq_mul,nsmul_eq_mul,area,mul_assoc]

end NonLocalLib.Application.C9.Embedding
