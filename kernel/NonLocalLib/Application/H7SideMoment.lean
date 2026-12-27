module

public import NonLocalLib.Application.H7SideDirection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration by parts in the translation parameter
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}

open Slide
namespace Direction
variable (L : Direction i m)

theorem moment (hp : 0 < p) (u : X) :
    (∫ t in (0:ℝ)..1, t^p • L.S.move t (L.d u)) = p • L.S.potential p (i u) := by
  have hu : Continuous (fun t : ℝ => t^p) :=
    continuous_id.rpow_const (fun _ => Or.inr hp.le)
  have hd : ∀ t ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1),
      HasDerivAt (fun t : ℝ => t^p) (p * kernel p t) t := by
    rw [min_eq_left zero_le_one,max_eq_right zero_le_one]
    intro t ht
    exact Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
  have dv : ∀ t ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1),
      HasDerivAt (fun t => L.S.move t (i u)) (-(L.S.move t (L.d u))) t := by
    rw [min_eq_left zero_le_one,max_eq_right zero_le_one]
    exact L.deriv u
  have he := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    hu.continuousOn (L.S.cont (i u)).continuousOn hd dv
    ((kernel_int hp 0 1).const_mul p) ((L.S.cont (L.d u)).intervalIntegrable _ _).neg
  simp only [smul_neg,intervalIntegral.integral_neg,L.S.vanish 1 le_rfl,smul_zero,
    Real.zero_rpow hp.ne',zero_smul,sub_zero,zero_sub,neg_inj,mul_smul] at he
  rw [he,intervalIntegral.integral_smul]
  rfl

theorem clock (hp : 0 < p) (v : H) :
    L.S.potential p (L.x v) = L.x (L.S.potential p v) -
      ∫ t in (0:ℝ)..1, t^p • L.S.move t v := by
  have hc := L.S.field_int hp v 0 1
  have hh : Continuous (fun t : ℝ => t^p • L.S.move t v) :=
    (continuous_id.rpow_const (fun _ => Or.inr hp.le)).smul (L.S.cont v)
  rw [potential,potential,← L.x.intervalIntegral_comp_comm hc,
    ← intervalIntegral.integral_sub
      ⟨L.x.integrable_comp hc.1,L.x.integrable_comp hc.2⟩ (hh.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le zero_le_one]
  apply Eventually.of_forall
  intro t ht
  rw [field,field,L.translate t ht.1.le,smul_sub,map_smul,smul_smul,kernel,
    ← Real.rpow_add_one ht.1.ne',sub_add_cancel]

end Direction

end NonLocalLib.Application.H7.OneSided
