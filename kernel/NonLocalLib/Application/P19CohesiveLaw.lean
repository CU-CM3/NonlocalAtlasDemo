module
public import NonLocalLib.Application.P19WindowData
public import NonLocalLib.Application.P18P19BondFlow
public import NonLocalLib.Kernel.InfluenceMass
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · A smooth cohesive potential with prescribed slope and plateau
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Calibration
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P18P19.BondFlow
variable {a b s t : ℝ} {d k : ℕ}

/-- Slope a at the origin, saturation b. -/
def law (a b t : ℝ) := b * (1 - Real.exp (-(a/b*t)))

def slope (a b t : ℝ) := a * Real.exp (-(a/b*t))

theorem law_zero (a b : ℝ) : law a b 0 = 0 := by simp [law]

theorem law_smooth (a b : ℝ) : ContDiff ℝ ⊤ (law a b) := by
  unfold law
  fun_prop

theorem law_pos (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    0 < law a b t := by
  exact mul_pos hb (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))))

theorem law_concave (a : ℝ) (hb : 0 < b) : ConcaveOn ℝ (Ici 0) (law a b) := by
  refine ⟨convex_Ici _,?_⟩
  intro x _ y _ s t hs ht hst
  have h := convexOn_exp.2 (mem_univ (-(a/b*x))) (mem_univ (-(a/b*y))) hs ht hst
  simp only [smul_eq_mul] at h ⊢
  rw [show s * -(a/b*x) + t * -(a/b*y) = -(a/b*(s*x+t*y)) by ring] at h
  unfold law
  linarith only [mul_le_mul_of_nonneg_left h hb.le,congrArg (fun u => b*u) hst]

theorem law_deriv (a : ℝ) (hb : 0 < b) (t : ℝ) :
    HasDerivAt (law a b) (slope a b t) t := by
  have h := ((((hasDerivAt_id' t).const_mul (a/b)).neg.exp).const_sub 1).const_mul b
  convert h using 1
  · rfl
  simp only [slope,Pi.neg_apply]
  field_simp

theorem law_initial (a : ℝ) (hb : 0 < b) :
    Tendsto (fun t => law a b t / t) (𝓝[>] 0) (𝓝 a) := by
  simpa only [zero_add, law_zero, sub_zero, smul_eq_mul,← div_eq_inv_mul,
    slope,mul_zero,neg_zero,Real.exp_zero,mul_one] using
    (law_deriv a hb 0).tendsto_slope_zero_right

theorem law_plateau (ha : 0 < a) (hb : 0 < b) :
    Tendsto (law a b) atTop (𝓝 b) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_const_mul_atTop_of_pos (div_pos ha hb)).mpr tendsto_id))
  unfold law
  simpa only [Function.comp_def, id_eq, sub_zero, mul_one] using (h.const_sub 1).const_mul b

#print axioms law_zero
#print axioms law_smooth
#print axioms law_pos
#print axioms law_concave
#print axioms law_deriv
#print axioms law_initial
#print axioms law_plateau

end NonLocalLib.Application.P19.Calibration
