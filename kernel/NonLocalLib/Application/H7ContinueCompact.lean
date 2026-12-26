module

public import NonLocalLib.Application.H7ContinueSpectral
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Positivity

/-!
# H7 · Spectral transfer for the continuous inverse

An injective compact positive symmetric inverse on a real Hilbert
space suffices. The full Hilbert basis is obtained from the compact
spectral theorem. No finite truncation error is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Module Module.End
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S : H →L[ℝ] H} {C : ℝ}

structure Inverse (S : H →L[ℝ] H) : Prop where
  compact : IsCompactOperator S
  symmetric : S.toLinearMap.IsSymmetric
  nonnegative : ∀ x, 0 ≤ ⟪S x,x⟫
  injective : Function.Injective S

/-- The eigenvalue λ is that of the differential operator, so the
corresponding eigenvalue of its elliptic inverse is 1/λ. -/
def Eigen (S : H →L[ℝ] H) (e : H) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ x, ⟪e,x⟫ = μ * ⟪e,S x⟫

theorem Inverse.eigen (h : Inverse S) {e : H} {r : ℝ} (he : S e = r • e)
    (hn : ‖e‖ = 1) : Eigen S e r⁻¹ := by
  have hr := h.nonnegative e
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,one_pow,mul_one] at hr
  have hz : r ≠ 0 := by
    intro hz
    rw [hz,zero_smul,← map_zero S] at he
    have he' := h.injective he
    rw [he',norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨inv_pos.mpr (hr.lt_of_ne hz.symm), ?_⟩
  intro x
  have hh : ⟪S e,x⟫ = ⟪e,S x⟫ := h.symmetric e x
  rw [← hh,he,real_inner_smul_left,inv_mul_cancel_left₀ hz]

variable [CompleteSpace H]

theorem Inverse.transfer (h : Inverse S) {x y : H} (hC : 0 ≤ C)
    (he : ∀ e μ, Eigen S e μ → |⟪e,x⟫| ≤ C * |⟪e,y⟫|) :
    ‖x‖ ≤ C * ‖y‖ := by
  let V := fun r : ℝ => eigenspace S.toLinearMap r
  have hV (r : ℝ) : FiniteDimensional ℝ (V r) := by
    rcases eq_or_ne r 0 with rfl|hne
    · have hzero (K : Submodule ℝ H) (heq : K = ⊥) : FiniteDimensional ℝ K := by
        subst K
        infer_instance
      exact hzero _ ((eigenspace_zero S.toLinearMap).trans (LinearMap.ker_eq_bot.mpr h.injective))
    · exact ContinuousLinearMap.finite_dimensional_eigenspace h.compact r hne
  let b := fun r : ℝ => stdOrthonormalBasis ℝ (V r)
  let ι := (r : ℝ) × Fin (finrank ℝ (V r))
  let v : ι → H := fun i => (V i.1).subtypeₗᵢ (b i.1 i.2)
  have ho : Orthonormal ℝ v :=
    h.symmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun r => (b r).orthonormal)
  have hspan : (⨆ r, V r) ≤ Submodule.span ℝ (Set.range v) := by
    refine iSup_le fun r w hw => ?_
    let z : V r := ⟨w,hw⟩
    have eh := congrArg (V r).subtypeₗᵢ ((b r).sum_repr z)
    rw [map_sum] at eh
    change (V r).subtypeₗᵢ z ∈ _
    rw [← eh]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨⟨r,i⟩,rfl⟩))
  have htop : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    refine eq_bot_iff.mpr ((Submodule.orthogonal_le hspan).trans ?_)
    exact (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      h.compact h.symmetric).le
  let B := HilbertBasis.mkOfOrthogonalEqBot ho htop
  have hB : ⇑B = v := HilbertBasis.coe_mkOfOrthogonalEqBot ho htop
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow]
  refine hasSum_le ?_ (B.hasSum_norm_inner_sq x) ((B.hasSum_norm_inner_sq y).mul_left (C^2))
  intro i
  have eh : S (B i) = i.1 • B i := by
    rw [hB]
    exact mem_eigenspace_iff.mp (b i.1 i.2).property
  have hi := he (B i) _ (h.eigen eh (B.orthonormal.1 i))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← mul_pow]
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))).mpr hi

#print axioms Inverse.transfer

end NonLocalLib.Application.H7Continue
