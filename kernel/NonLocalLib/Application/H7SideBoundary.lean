module

public import NonLocalLib.Application.H7SideTwoTriangles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivation of the zero-mean condition from the two endpoint primitives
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
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ b₀ x y : ℝ}
namespace UnitGrid

namespace Reading
variable (A : Reading L T e)

omit [CompleteSpace H] in
theorem mass (v : H) : ⟪v,e⟫ = ∫ x, A.J v x ∂Slide.segment := by
  rw [← A.J.inner_map_map,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.one] with x hx
  rw [Real.inner_apply,hx,mul_one]

include A in
omit [CompleteSpace H] in
theorem unit_norm : ‖e‖ = 1 := by
  have h := A.mass e
  rw [real_inner_self_eq_norm_sq,integral_congr_ae A.one,integral_const,smul_eq_mul] at h
  have h₁ : ‖e‖^2 = 1 := by simpa [Slide.segment,Real.volume_real_Ioc] using h
  nlinarith only [norm_nonneg e,h₁]

include A in
theorem complement (h : L.S.Paired T.S) (v : H) :
    L.S.potential 1 v + T.S.potential 1 v = ⟪v,e⟫ • e := by
  apply ext_inner_right ℝ
  intro u
  rw [inner_add_left,real_inner_smul_left,real_inner_comm _ e,A.mass,A.mass,
    real_inner_comm _ (T.S.potential 1 v),← L.S.pairing h one_pos,A.half_formula,A.half_formula,
    add_half,mul_comm]

include A in
theorem boundary (h : L.S.Paired T.S) (hs : ∀ u, T.d u = - L.d u)
    (lift : ∀ v, ⟪v,e⟫ = 0 → ∃ u, L.d u = v) : Ends L T e where
  unit := A.unit_norm
  sign := hs
  lift := lift
  primitive := A.complement h
  zero u := by
    have he := A.complement h (L.d u)
    have ht := T.primitive u
    rw [hs,show -L.d u = (-1:ℝ) • L.d u by simp,T.S.potential_smul one_pos,neg_one_smul] at ht
    rw [L.primitive,← ht,neg_add_cancel] at he
    exact (smul_eq_zero.mp he.symm).resolve_right
      (norm_pos_iff.mp (by rw [A.unit_norm]; exact one_pos))

end Reading

end UnitGrid

end NonLocalLib.Application.H7.OneSided
