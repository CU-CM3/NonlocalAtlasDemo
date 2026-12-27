module

public import NonLocalLib.Application.G8Representative
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A smooth annular averaging profile and a compact primitive
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}

def ramp (t : ℝ) := Real.smoothTransition (4*t-2)

theorem ramp_smooth : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 4*t-2))

theorem ramp_left (h : t < 1/2) : ramp =ᶠ[𝓝 t] fun _ => 0 :=
  (gt_mem_nhds h).mono fun _ hy => Real.smoothTransition.zero_of_nonpos (by linarith)

theorem ramp_right (h : 3/4 < t) : ramp =ᶠ[𝓝 t] fun _ => 1 :=
  (lt_mem_nhds h).mono fun _ hy => Real.smoothTransition.one_of_one_le (by linarith)

theorem ramp_nonneg (t : ℝ) : 0 ≤ deriv ramp t := by
  have hm : Monotone ramp := fun _ _ h => Real.smoothTransition.monotone (by linarith)
  exact hm.deriv_nonneg

theorem ramp_increases : ∃ t > (0:ℝ), 0 < deriv ramp t := by
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope ramp (deriv ramp) (by norm_num : (0:ℝ)<1)
    ramp_smooth.continuous.continuousOn (fun t _ =>
      (ramp_smooth.differentiable (by simp) t).hasDerivAt)
  exact ⟨t,ht.1,by rw [hd,(ramp_left (t:=0) (by norm_num)).self_of_nhds,
    (ramp_right (t:=1) (by norm_num)).self_of_nhds]; norm_num⟩

def scalar (n : ℕ) (t : ℝ) := deriv ramp t * t / t^n

def primitive (n : ℕ) (t : ℝ) := (ramp t - ramp (2*t)) / t^n

theorem scalar_smooth (n : ℕ) : ContDiff ℝ ∞ (scalar n) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1/2)] with t h
    simp [scalar,(ramp_left h).deriv_eq]
  exact ((contDiff_infty_iff_deriv.mp ramp_smooth).2.contDiffAt.mul contDiffAt_id).div
    (contDiffAt_id.pow _) (pow_ne_zero _ ht)

theorem primitive_smooth (n : ℕ) : ContDiff ℝ ∞ (primitive n) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1/4)] with t h
    simp [primitive,(ramp_left (show t < 1/2 by linarith)).self_of_nhds,
      (ramp_left (show 2*t < 1/2 by linarith)).self_of_nhds]
  have h₂ : ContDiff ℝ ∞ (fun z : ℝ => ramp (2*z)) :=
    ramp_smooth.comp (contDiff_const.mul contDiff_id)
  exact (ramp_smooth.contDiffAt.sub h₂.contDiffAt).div
    (contDiffAt_id.pow _) (pow_ne_zero _ ht)

theorem profile_id (n : ℕ) (ht : 0 < t) :
    n * primitive n t + t * deriv (primitive n) t =
      scalar n t - 2^n * scalar n (2*t) := by
  have h₁ (t) := (ramp_smooth.differentiable (by simp) t).hasDerivAt
  have h₂ : HasDerivAt (fun z : ℝ => ramp (2*z)) (deriv ramp (2*t)*2) t := by
    simpa [Function.comp_def] using (h₁ (2*t)).comp t ((hasDerivAt_id' t).const_mul 2)
  have eq : (fun z : ℝ => primitive n z * z^n) =ᶠ[𝓝 t] (fun z => ramp z - ramp (2*z)) := by
    filter_upwards [lt_mem_nhds ht] with z hz
    simp [primitive,(show 0 < z from hz).ne']
  have h₃ := ((primitive_smooth n).differentiable (by simp) t).hasDerivAt.mul
    (hasDerivAt_pow n t)
  have he := (h₃.congr_of_eventuallyEq eq.symm).unique ((h₁ t).sub h₂)
  have hp : t^(n-1)*t*n = t^n * (n:ℝ) := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one,← pow_succ]
  unfold scalar
  rw [mul_pow]
  field_simp
  rw [mul_comm 2 t] at he
  linear_combination t * he - primitive n t * hp

end NonLocalLib.Application.G8.Interior
