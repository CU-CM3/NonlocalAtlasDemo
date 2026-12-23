module

public import Applications.N5MinimumNorm
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Independent stress test of moment fitting under refinement

The neighborhood is the disk of radius δ in the real plane. The six
nodes are quadratically unisolvent for every 0 < δ ≤ 1/32. Their
relative positions approach two parallel lines as δ tends to zero.
Their separation and local covering radii both have order δ.

This is an independent scalar example. It does not construct a whole
peridynamic mesh or amend the interpretation of any article.
-/

@[expose] public section
noncomputable section
namespace Applications.N5Refinement
open MeasureTheory Metric Matrix NonlocalKernel.MinimumNorm Applications.N5MinimumNorm
open scoped Pointwise

abbrev J := Fin 6

def relative (δ : ℝ) : J → ℂ :=
  ![⟨1/16,-1/2⟩, ⟨1/16,0⟩, ⟨1/16,1/2⟩, ⟨-1/16,-1/2⟩, ⟨-1/16+δ,0⟩, ⟨-1/16,1/2⟩]

def nodes (δ : ℝ) (j : J) : ℂ := δ • relative δ j

def basis (i : J) (z : ℂ) : ℝ :=
  ![1,z.re,z.im,z.re^2,z.re*z.im,z.im^2] i

def tests (δ : ℝ) (i : J) (z : ℂ) : ℝ := basis i (δ⁻¹ • z)

def design (δ : ℝ) : Matrix J J ℝ := samples basis (relative δ)
def data : J → ℝ := moments basis (volume.restrict N5.disk)
def fitted (δ : ℝ) : J → ℝ := weights (design δ) data
def physical (δ : ℝ) : J → ℝ := (δ^2) • fitted δ

variable {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/32)

include hd hs

theorem relative_inside (j : J) : relative δ j ∈ N5.disk := by
  apply N5.in_disk
  fin_cases j <;> norm_num [relative]
  nlinarith

theorem inside (j : J) : nodes δ j ∈ ball (0:ℂ) δ := by
  rw [← smul_unitBall_of_pos hd]
  exact Set.smul_mem_smul_set (relative_inside hd hs j)

theorem away (j : J) : δ/32 ≤ dist (nodes δ j) 0 := by
  have he : 1/32 ≤ |(relative δ j).re| := by
    fin_cases j <;> norm_num [relative]
    exact le_trans (by linarith) (neg_le_abs _)
  rw [dist_zero_right, nodes, norm_smul, Real.norm_of_nonneg hd.le]
  exact (show δ/32 = δ * (1/32) by ring).trans_le
    (mul_le_mul_of_nonneg_left (he.trans (Complex.abs_re_le_norm _)) hd.le)

theorem separated (i j : J) (hne : i ≠ j) : δ/16 ≤ dist (nodes δ i) (nodes δ j) := by
  have he : 1/16 ≤ |(relative δ i).re - (relative δ j).re| ∨
      1/16 ≤ |(relative δ i).im - (relative δ j).im| := by
    fin_cases i <;> fin_cases j <;> norm_num at hne <;> norm_num [relative]
    all_goals first
      | exact le_trans (by linarith) (le_abs_self _)
      | exact le_trans (by linarith) (neg_le_abs _)
  have hb : 1/16 ≤ ‖relative δ i - relative δ j‖ := by
    rcases he with he | he
    · exact he.trans (by simpa only [Complex.sub_re] using
        Complex.abs_re_le_norm (relative δ i - relative δ j))
    · exact he.trans (by simpa only [Complex.sub_im] using
        Complex.abs_im_le_norm (relative δ i - relative δ j))
  rw [dist_eq_norm, nodes, nodes, ← smul_sub, norm_smul, Real.norm_of_nonneg hd.le]
  exact (show δ/16 = δ * (1/16) by ring).trans_le
    (mul_le_mul_of_nonneg_left hb hd.le)

theorem covers (y : ℂ) (hy : y ∈ ball (0:ℂ) δ) :
    ∃ j, dist y (nodes δ j) ≤ 2*δ := by
  have h0 := mem_ball.mp (inside hd hs 0)
  refine ⟨0, (dist_triangle y 0 _).trans ?_⟩
  rw [dist_comm 0]
  linarith [mem_ball.mp hy]

omit hd hs in
theorem synthesis (δ : ℝ) (c : J → ℝ) (j : J) :
    ((design δ)ᵀ *ᵥ c) j = c 0 + c 1 * (relative δ j).re + c 2 * (relative δ j).im +
      c 3 * (relative δ j).re ^ 2 + c 4 * (relative δ j).re * (relative δ j).im +
      c 5 * (relative δ j).im ^ 2 := by
  norm_num [design, samples, mulVec, dotProduct, basis, Fin.sum_univ_succ]
  ring

theorem unisolvent (c : J → ℝ) (hc : (design δ)ᵀ *ᵥ c = 0) : c = 0 := by
  have he (j : J) := (synthesis δ c j).symm.trans (congrFun hc j)
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  have h4 := he 4
  have h5 := he 5
  norm_num [relative] at h0 h1 h2 h3 h4 h5
  have hb : c 1 = 0 := by linarith only [h0,h1,h2,h3,h5]
  rw [hb] at h4
  have hz : c 3 * (δ * (δ - 1/8)) = 0 := by linarith only [h1,h4,hb]
  have hc3 := (mul_eq_zero.mp hz).resolve_right
    (mul_ne_zero hd.ne' (show δ-1/8 ≠ 0 by linarith))
  funext j
  fin_cases j <;> norm_num <;> linarith only [h0,h1,h2,h3,h5,hc3]

theorem independent : LinearIndependent ℝ (design δ).row := by
  apply vecMul_injective_iff.mp
  intro a b h
  apply sub_eq_zero.mp
  apply unisolvent hd hs
  rw [mulVec_sub, mulVec_transpose, mulVec_transpose, sub_eq_zero]
  exact h

omit hs in
theorem samples_scaled : samples (tests δ) (nodes δ) = design δ := by
  ext i j
  simp only [samples, Matrix.of_apply, tests, nodes, inv_smul_smul₀ hd.ne', design]

omit hs in
theorem moments_scaled :
    moments (tests δ) (volume.restrict (ball (0 : ℂ) δ)) = (δ^2) • data := by
  funext i
  have he := Measure.setIntegral_comp_smul (volume : Measure ℂ) (tests δ i) N5.disk hd.ne'
  simp only [tests, inv_smul_smul₀ hd.ne', N5.disk, smul_unitBall_of_pos hd,
    Complex.finrank_real_complex, abs_of_pos (by positivity : 0 < (δ^2)⁻¹),
    smul_eq_mul] at he
  change _ = δ^2 * ∫ z in ball (0:ℂ) 1, basis i z
  rw [he, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rfl

/-- Physical minimum-norm fit with all six exact moment integrals. -/
theorem optimizer :
    IsMinimum (samples (tests δ) (nodes δ))
      (moments (tests δ) (volume.restrict (ball (0:ℂ) δ))) (physical δ) := by
  rw [samples_scaled hd, moments_scaled hd]
  have hb := independent hd hs
  have hw : design δ *ᵥ physical δ = δ^2 • data := by
    rw [physical, mulVec_smul, fitted, (isMinimum_weights hb _).1]
  refine ⟨hw, ?_⟩
  intro v hv
  rw [mulVec_injective_of_isUnit (linearIndependent_row_iff_isUnit.mp hb) (hv.trans hw.symm)]

omit hd hs in
lemma tests_integrable (δ : ℝ) (i : J) :
    Integrable (tests δ i) (volume.restrict (ball (0:ℂ) δ)) := by
  have hc : Continuous (tests δ i) := by
    unfold tests basis
    fin_cases i <;> norm_num <;> fun_prop
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) δ)).mono_set
    ball_subset_closedBall

/-- Both the unweighted and kernel-weighted quadratic constraints are
reproduced. Use r = 1 or r = 1/δ, respectively. -/
theorem exact_quadratic (r a b c d e f : ℝ) :
    let P := fun z : ℂ => r * (a + b*z.re + c*z.im + d*z.re^2 + e*z.re*z.im + f*z.im^2)
    NonlocalKernel.Quadrature.eval Finset.univ (physical δ) (P ∘ nodes δ) =
      ∫ z in ball (0:ℂ) δ, P z := by
  let h : J → ℝ := ![r*a,r*b*δ,r*c*δ,r*d*δ^2,r*e*δ^2,r*f*δ^2]
  have he (z : ℂ) : (∑ i, h i * tests δ i z) =
      r * (a + b*z.re + c*z.im + d*z.re^2 + e*z.re*z.im + f*z.im^2) := by
    norm_num [h, tests, basis, Fin.sum_univ_succ, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    field_simp
    ring
  have hp := span_exact (tests δ) (nodes δ) (volume.restrict (ball (0:ℂ) δ))
    (tests_integrable δ) (optimizer hd hs).1 h
  simp_rw [he] at hp
  exact hp

#print axioms separated
#print axioms optimizer
#print axioms exact_quadratic

end Applications.N5Refinement
