module

public import NonLocalLib.Application.B7FlowDamp
public import NonLocalLib.Application.B7FlowTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Evolution under a Gårding inequality and the graph-norm estimate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}

variable {m L M : ℝ} {J : V →L[ℝ] H} {A : Paths T V →L[ℝ] Paths T V}

variable {u d : Paths T V} {x : H}


def Garding (J : V →L[ℝ] H) (A : Paths T V →L[ℝ] Paths T V) (m L : ℝ) :=
  ∀ z, m * ‖z‖^2 - L * ‖lift T J z‖^2 ≤ ⟪A z,z⟫

theorem Garding.shift (hg : Garding J A m L) (z : Paths T V) :
    m * ‖z‖^2 ≤ ⟪shifted J L A z,z⟫ := by
  rw [shifted,add_apply,smul_apply,inner_add_left,real_inner_smul_left,gram_paths,
    real_inner_self_eq_norm_sq]
  exact sub_le_iff_le_add.mp (hg z)

theorem unique (hj : Function.Injective J) (ha : Local A) (hm : 0 < m)
    (hg : Garding J A m L) {f v : Paths T V}
    (hu : Primitive J x u (f-A u)) (hv : Primitive J x v (f-A v)) : u = v := by
  have he := coercive_unique hj hm hg.shift (damp ha hu L) (damp ha hv L)
  simpa only [weight_inverse] using congrArg (weight L) he

def cost (T m L : ℝ) := rate L T * ((1 + m⁻¹) * (rate (-L) T + 1))

theorem cost_pos (T L : ℝ) (hm : 0 < m) : 0 < cost T m L :=
  mul_pos (rate_pos L T) (mul_pos (by positivity) (add_pos (rate_pos (-L) T) one_pos))

theorem existence (ha : Local A) (hm : 0 < m) (hg : Garding J A m L)
    (x : H) (f : Paths T V) :
    ∃ u, Primitive J x u (f - A u) ∧ ‖u‖ ≤ cost T m L * (‖f‖ + ‖x‖) := by
  obtain ⟨v,hv,he⟩ := coercive_exists J hm hg.shift x (weight (-L) f)
  refine ⟨weight L v,undamp ha he,(weight_norm L v).trans ?_⟩
  rw [cost,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (rate_pos L T).le
  nlinarith only [weight_norm (-L) f,norm_nonneg f,
    mul_nonneg (rate_pos (-L) T).le (norm_nonneg x)]

def wNorm (u d : Paths T V) := √(‖u‖^2 + ‖d‖^2)

theorem evolution (hj : Function.Injective J) (ha : Local A) (hm : 0 < m)
    (hg : Garding J A m L) (hb : ‖A‖ ≤ M) (x : H) (f : Paths T V) :
    ∃ u, Primitive J x u (f - A u) ∧
      wNorm u (f - A u) ≤ (1+(1+M)*cost T m L) * (‖f‖ + ‖x‖) ∧
      ∀ v, Primitive J x v (f - A v) → v = u := by
  obtain ⟨u,hu,he⟩ := existence ha hm hg x f
  refine ⟨u,hu,?_,fun v hv => unique hj ha hm hg hv hu⟩
  have h₀ := (norm_nonneg A).trans hb
  have hd := (norm_sub_le f (A u)).trans (add_le_add le_rfl
    ((A.le_opNorm u).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg u))))
  have hw : wNorm u (f - A u) ≤ ‖u‖ + ‖f - A u‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [mul_nonneg (norm_nonneg u) (norm_nonneg (f-A u))]
  linarith only [hw,hd,mul_le_mul_of_nonneg_left he (show 0 ≤ 1+M by positivity),norm_nonneg x]

#print axioms evolution

end NonLocalLib.Application.B7.Flow
