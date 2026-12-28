module

public import NonLocalLib.Application.H4FifthSine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Normalization and orthogonality for the interval sine modes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
namespace Sine
variable {M : ℝ} {ν : Measure (Icc 0 M)} [IsFiniteMeasure ν]

theorem norm_integral (hM : 0 < M) (n : ℕ) :
    (∫ z, mode M n z * mode M n z ∂domain hM) = 1 := by
  have hc : Continuous (fun z => mode M n z * mode M n z) :=
    (mode M n).continuous.mul (mode M n).continuous
  rw [domain_integral hM hc]
  let k := freq M n
  have hk : 0 < k := freq_pos hM n
  let F := fun z => z/M - sin (k*z)*cos (k*z)/(M*k)
  have hcF : Continuous F :=
    (continuous_id.div_const _).sub (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const _)
  have hder (z : ℝ) (hz : z ∈ Ioo 0 M) :
      HasDerivAt F (mode M n (projIcc 0 M hM.le z)*mode M n (projIcc 0 M hM.le z)) z := by
    rw [unclamp hM n (Ioo_subset_Icc_self hz),wave]
    have hs := (hasDerivAt_id' z).const_mul k
    have hd := ((hasDerivAt_id' z).div_const M).sub ((hs.sin.mul hs.cos).div_const (M*k))
    apply hd.congr_deriv
    change _ = amplitude M * sin (k*z) * (amplitude M * sin (k*z))
    rw [← sq,mul_pow,amplitude,Real.sq_sqrt (by positivity)]
    have hsc := sin_sq_add_cos_sq (k*z)
    field_simp
    nlinarith
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hM.le
    hcF.continuousOn hder ((hc.comp continuous_projIcc).intervalIntegrable _ _)
  rw [hi]
  simp only [F,k,right_sin hM,zero_mul,zero_div,sub_zero,mul_zero,sin_zero,div_self hM.ne']

theorem off_diagonal (hM : 0 < M) {m n : ℕ} (hmn : m ≠ n) :
    (∫ z, mode M m z * mode M n z ∂domain hM) = 0 := by
  let p := projIcc 0 M hM.le
  obtain ⟨_,hm⟩ := (spectrum hM).eigen m
  obtain ⟨_,hn⟩ := (spectrum hM).eigen n
  have hc : Continuous (fun z => mode M m z * mode M n z) :=
    (mode M m).continuous.mul (mode M n).continuous
  rw [domain_integral hM hc]
  let I := ∫ r in (0:ℝ)..M, mode M m (p r) * mode M n (p r)
  have he : -eigenvalue M n * I = -eigenvalue M m * I := by
    unfold I
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
    apply Eq.trans _ ((hn.green hm hM).trans _)
    · congr 1
      funext r
      dsimp only [p]
      ring
    congr 1
    funext r
    dsimp only [p]
    ring
  exact (mul_eq_mul_right_iff.mp he).resolve_left
    (fun h => hmn ((eigen_strict hM).injective (neg_injective h.symm)))

#print axioms norm_integral
#print axioms off_diagonal

end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
