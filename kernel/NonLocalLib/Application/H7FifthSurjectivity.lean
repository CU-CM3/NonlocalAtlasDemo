module

public import NonLocalLib.Application.H7FifthClosed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Surjectivity of every shift in the analysis wedge
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}

def pencil (T : E →ₗ[ℂ] E) (z : ℂ) : E →ₗ[ℂ] E := LinearMap.id + z • T

theorem pencil_value (x : E) : pencil T z x = x + z • T x := rfl

theorem perpendicular_zero (S : Sectorial T K) (hK : 0 ≤ K) (hz : Wedge K z)
    {x : E} (hp : inner ℂ (pencil T z x) x = 0) : x = 0 := by
  by_cases h : z = 0
  · simpa [h,pencil_value] using hp
  rw [pencil_value,inner_add_left,inner_smul_left,inner_self_eq_norm_sq_to_K] at hp
  let a := ((‖z‖^2:ℝ):ℂ)*inner ℂ (T x) x
  have he : (0:ℂ) = a + z * ((‖x‖^2:ℝ):ℂ) := by
    have hh := congrArg (fun v : ℂ => z*v) hp
    rw [mul_zero,mul_add,← mul_assoc _ _ (inner ℂ _ _),Complex.mul_conj,
      Complex.normSq_eq_norm_sq] at hh
    rw [add_comm,Complex.ofReal_pow]
    exact hh.symm
  have ha : |a.im| ≤ K*a.re := by
    simp only [a,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      add_zero,sub_zero,abs_mul,abs_of_nonneg (sq_nonneg ‖z‖)]
    rw [mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (S _) (sq_nonneg _)
  have hv := hz.project hK (sq_nonneg _) ha he
  rw [norm_zero,mul_zero] at hv
  by_contra hn
  exact (mul_pos (norm_pos_iff.mpr h) (pow_pos (norm_pos_iff.mpr hn) _)).not_ge hv

theorem pencil_bijective [CompleteSpace E] (S : Sectorial T K) (hK : 0 < K)
    (hz : Wedge K z) : Function.Bijective (pencil T z) := by
  let G : ℝ≥0 := ⟨gain K,zero_le_one.trans (gain_one hK.le)⟩
  have h : AntilipschitzWith G (pencil T z) :=
    AddMonoidHomClass.antilipschitz_of_bound _ (S.stable hz hK.le)
  let L : E →L[ℂ] E := ⟨pencil T z,continuous_id.add
    ((sectorial_continuous S hK).const_smul z)⟩
  have hc : IsClosed ((pencil T z).range : Set E) := h.isClosed_range L.uniformContinuous
  let : CompleteSpace (pencil T z).range := hc.isComplete.completeSpace_coe
  refine ⟨h.injective,LinearMap.range_eq_top.mp (Submodule.orthogonal_eq_bot_iff.mp ?_)⟩
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  exact perpendicular_zero S hK.le hz
    ((Submodule.mem_orthogonal _ _).mp hx _ (LinearMap.mem_range.mpr ⟨x,rfl⟩))

#print axioms pencil_bijective

end NonLocalLib.Application.H7.Fifth
