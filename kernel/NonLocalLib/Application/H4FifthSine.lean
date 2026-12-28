module

public import NonLocalLib.Application.H4FifthInteriorIntervalFourth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The interval Dirichlet modes in Remark 3.5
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

def amplitude (M : ℝ) := √(2/M)

def freq (M : ℝ) (n : ℕ) := ((n : ℝ)+1)*(π/M)

def eigenvalue (M : ℝ) (n : ℕ) := (freq M n)^2

def wave (M : ℝ) (n : ℕ) (x : ℝ) := amplitude M * sin (freq M n*x)

def mode (M : ℝ) (n : ℕ) : C(Icc 0 M,ℝ) :=
  ⟨fun z => wave M n z.val,continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_subtypeVal))⟩

theorem amp_pos (hM : 0 < M) : 0 < amplitude M := by
  unfold amplitude
  positivity

theorem freq_pos (hM : 0 < M) (n : ℕ) : 0 < freq M n := by
  unfold freq
  positivity

theorem eigen_strict (hM : 0 < M) : StrictMono (eigenvalue M) := by
  intro m n hm
  apply (sq_lt_sq₀ (freq_pos hM m).le (freq_pos hM n).le).mpr
  apply mul_lt_mul_of_pos_right _ (div_pos pi_pos hM)
  exact add_lt_add_left (Nat.cast_lt.mpr hm) _

theorem gap (hM : 0 < M) : ∃ c > 0, ∀ n, c ≤ eigenvalue M n :=
  ⟨_,pow_pos (freq_pos hM 0) 2,fun n => (eigen_strict hM).monotone (Nat.zero_le n)⟩

theorem right_sin (hM : 0 < M) (n : ℕ) : sin (freq M n*M) = 0 := by
  rw [freq,mul_assoc,div_mul_cancel₀ _ hM.ne',← Nat.cast_succ]
  exact sin_nat_mul_pi _

theorem unclamp (hM : 0 < M) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 M) :
    mode M n (projIcc 0 M hM.le x) = wave M n x := by
  rw [projIcc_of_mem _ hx]
  rfl

theorem spectrum (hM : 0 < M) : Spectrum 0 M (fun _ => 1) (eigenvalue M) (mode M) := by
  refine ⟨hM,fun _ => zero_lt_one,continuous_const,fun n => ?_⟩
  let p := fun x => amplitude M * (cos (freq M n*x)*freq M n)
  have hc : Continuous (fun z => mode M n (projIcc 0 M hM.le z)) :=
    (mode M n).continuous.comp continuous_projIcc
  refine ⟨p,hc,continuous_const.mul hc,?_,?_,?_,?_,?_⟩
  · exact continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const)
  · rw [unclamp hM n (left_mem_Icc.mpr hM.le),wave,mul_zero,sin_zero,mul_zero]
  · rw [unclamp hM n (right_mem_Icc.mpr hM.le),wave,right_sin hM,mul_zero]
  · intro z hz
    have hd := (((hasDerivAt_id' z).const_mul (freq M n)).sin).const_mul (amplitude M)
    rw [mul_one] at hd
    rw [one_mul]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with x hx
    exact unclamp hM n (Ioo_subset_Icc_self hx)
  intro z hz
  rw [unclamp hM n (Ioo_subset_Icc_self hz),wave,eigenvalue]
  have hd := ((((hasDerivAt_id' z).const_mul (freq M n)).cos).mul_const
    (freq M n)).const_mul (amplitude M)
  exact hd.congr_deriv (by ring)

#print axioms gap
#print axioms spectrum

end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
