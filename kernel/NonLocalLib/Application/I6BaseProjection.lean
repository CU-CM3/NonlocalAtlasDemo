module
public import NonLocalLib.Application.I6ProjectedScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · The two estimates for the bottom L² projection

A first-order approximation on the base yields the fractional complement
estimate with no elliptic duality assumption. Only base finite element
functions need the first-order inverse inequality.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Base
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

variable {W : Submodule ℝ H} [W.HasOrthogonalProjection]

/-- A first-order inverse estimate in the energy norm of the base. -/
def Inverse (B : Base H F) (W : Submodule ℝ H) (C : ℝ) : Prop :=
  ∀ p ∈ W, ∃ u : F, B.inc u = p ∧ ‖u‖ ≤ C * ‖p‖

omit [W.HasOrthogonalProjection] in
theorem Inverse.fractional (inv : B.Inverse W K) (hK : 0 < K)
    (hs : s ∈ Ioo (0:ℝ) 1) {p : H} (hp : p ∈ W) :
    B.sob (1-s) p (K^(1-s)*‖p‖) := by
  obtain ⟨v,rfl,h⟩ := inv p hp
  exact interpolate_sob ⟨sub_nonneg.mpr hs.2.le,sub_le_self _ hs.1.le⟩ hK
    ((B.sob_energy v).mono h)

theorem projected_inverse (inv : B.Inverse W (K/h)) (hK : 0 < K) (hh : 0 < h)
    (hs : s ∈ Ioo (0:ℝ) 1) (e : H) :
    B.sob (1-s) (W.starProjection e)
      (K^(1-s)*h^(s-1)*‖W.starProjection e‖) := by
  have ht := inv.fractional (by positivity) hs (W.starProjection_apply_mem e)
  rw [Real.div_rpow hK.le hh.le,div_eq_mul_inv,← Real.rpow_neg hh.le,neg_sub] at ht
  exact ht

variable [CompleteSpace F] [CompleteSpace H]

theorem Means.negative (P : B.Means W K) (e : H) :
    ‖B.inc.adjoint (e-W.starProjection e)‖ ≤ K * ‖e-W.starProjection e‖ := by
  let q := e-W.starProjection e
  let u := B.inc.adjoint q
  obtain ⟨p,hp,he⟩ := P.2 u
  have hz : ⟪q,p⟫ = 0 := Submodule.starProjection_inner_eq_zero e p hp
  have eq : ‖u‖^2 = ⟪q,B.inc u - p⟫ := by
    rw [inner_sub_right,hz,sub_zero,← B.inc.adjoint_inner_left]
    exact (real_inner_self_eq_norm_sq _).symm
  change ‖u‖ ≤ K * ‖q‖
  by_cases hu : u = 0
  · rw [hu,norm_zero]
    exact mul_nonneg P.1 (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
  rw [← sq,eq]
  exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq
    (by ring))

theorem Means.fractional (P : B.Means W K) (hK : 0 < K)
    (hs : s ∈ Ioo (0:ℝ) 1) {e : H} (he : B.sob s e R) :
    ‖e-W.starProjection e‖ ≤ K^s * R := by
  let q := e-W.starProjection e
  have hq := interpolate_negative ⟨hs.1.le,hs.2.le⟩ hK
    ((B.negative_one q).mono (P.negative e))
  have hp := pair_dual he hq
  have eq : ⟪q,e⟫ = ‖q‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => arg 2; unfold q
    rw [inner_sub_right,show ⟪q,W.starProjection e⟫ = 0 from
      Submodule.starProjection_inner_eq_zero e _ (W.starProjection_apply_mem e),sub_zero]
  change ‖q‖ ≤ _
  by_cases h : q = 0
  · rw [h,norm_zero]
    exact mul_nonneg (Real.rpow_nonneg hK.le _) he.1
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [← sq,← eq]
  exact hp.trans_eq (by ring)

#print axioms Inverse.fractional
#print axioms projected_inverse
#print axioms Means.negative
#print axioms Means.fractional

end NonLocalLib.Application.I6.Graded.Base
