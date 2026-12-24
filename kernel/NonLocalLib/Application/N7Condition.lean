module

public import NonLocalLib.Application.N7ConditionMesh
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N7 · Uniform spectral conditioning at a fixed kernel

Du and Yin, arXiv:1902.08965v1, pp. 2, 8–9, 13, Theorem 4.5.
https://arxiv.org/pdf/1902.08965v1

Both matrix norms below are Euclidean operator norms. The uniform bound
ranges over every mesh size and every finite choice of nodes and cells,
for the same kernel, domain radius and mesh shape parameter.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N7.FixedKernel
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

variable {d : ℕ} {R δ γ : ℝ}

open scoped Matrix.Norms.L2Operator

variable {ρ : Space d → ℝ} {b h : ℝ}
variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J]

/-- The entries (3.4), including the free boundary nodes and the minus
sign from (3.3). Each basis function is the zero extension from §3. -/
def stiffnessMatrix (ρ : Space d → ℝ) (m : Mesh d J T R b h) : Matrix J J ℝ :=
  Matrix.of fun i j => -(∫ x in region m, diffusion ρ (m.basis j) x * m.basis i x)

omit [Fintype T] in
lemma assemble_single (m : Mesh d J T R b h) (j : J) :
    assemble m (EuclideanSpace.single j 1) = m.basis j := by
  funext x
  simp [assemble_apply, EuclideanSpace.single, PiLp.single_apply]

lemma entry_eq (ρ : Space d → ℝ) (m : Mesh d J T R b h) (i j : J) :
    stiffnessMatrix ρ m i j =
      stiffness ρ (assemble m (EuclideanSpace.single j 1)) (assemble m (EuclideanSpace.single i 1)) := by
  rw [assemble_single, assemble_single, stiffness_entry _ _ _ (region_measurable m)
    (basis_outside m i)]
  rfl

lemma matrix_element (A : Matrix J J ℝ) (i j : J) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (n := J) A (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫ =
      A i j := by
  rw [EuclideanSpace.inner_single_right, Matrix.ofLp_toEuclideanCLM]
  change 1 * (starRingEnd ℝ) (A.mulVec (Pi.single j 1) i) = _
  rw [Matrix.mulVec_single_one]
  simp

theorem matrix_representation (ρ : Space d → ℝ) (m : Mesh d J T R b h)
    (L : EuclideanSpace ℝ J ≃L[ℝ] EuclideanSpace ℝ J)
    (hL : ∀ v w, ⟪L v, w⟫ = stiffness ρ (assemble m v) (assemble m w)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := J) (stiffnessMatrix ρ m) = L.toContinuousLinearMap := by
  obtain ⟨A, hA⟩ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := J)).surjective L.toContinuousLinearMap
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (n := J) A = L.toContinuousLinearMap at hA
  rw [← hA]
  apply congrArg (fun M : Matrix J J ℝ => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := J) M)
  ext i j
  rw [entry_eq, ← matrix_element A i j, hA]
  exact (hL _ _).symm

theorem matrix_inverse (A : Matrix J J ℝ)
    (L : EuclideanSpace ℝ J ≃L[ℝ] EuclideanSpace ℝ J)
    (hL : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := J) A = L.toContinuousLinearMap) :
    IsUnit A ∧ ‖A‖ * ‖A⁻¹‖ = ‖L.toContinuousLinearMap‖ * ‖L.symm.toContinuousLinearMap‖ := by
  obtain ⟨B, hB⟩ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := J)).surjective
    L.symm.toContinuousLinearMap
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (n := J) B = L.symm.toContinuousLinearMap at hB
  have he : A * B = 1 := by
    apply (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := J)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (n := J) A *
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := J) B = 1
    rw [hL, hB]
    apply ContinuousLinearMap.ext
    exact fun v => L.apply_symm_apply v
  refine ⟨IsUnit.of_mul_eq_one B he, ?_⟩
  rw [Matrix.inv_eq_right_inv he, ← Matrix.l2_opNorm_toEuclideanCLM A,
    ← Matrix.l2_opNorm_toEuclideanCLM B, hL, hB]

lemma condition_from_form (hk : Kernel δ γ ρ) (m : Mesh d J T R b h)
    {a A B : ℝ} (ha : 0 < a) (hA : 0 < A) (hB : 0 < B)
    (coercive : ∀ f : Space d → ℝ, Field R f → a * massSq f ≤ stiffness ρ f f)
    (lower : ∀ v, A * h ^ d * ‖v‖ ^ 2 ≤ massSq (assemble m v))
    (upper : ∀ v, massSq (assemble m v) ≤ B * h ^ d * ‖v‖ ^ 2) :
    IsUnit (stiffnessMatrix ρ m) ∧
      ‖stiffnessMatrix ρ m‖ * ‖(stiffnessMatrix ρ m)⁻¹‖ ≤ 2 * B / (a * A) := by
  let S := formLinear hk (assemble m) (assemble_field m)
  have hbound := bilinear_bound hk (assemble m) (assemble_field m) (B * h ^ d) upper
  let F := S.mkContinuous₂ (2 * (B * h ^ d)) hbound
  have hf (v w : EuclideanSpace ℝ J) :
      F v w = stiffness ρ (assemble m v) (assemble m w) := rfl
  have hlow (v : EuclideanSpace ℝ J) : a * A * h ^ d * ‖v‖ ^ 2 ≤ F v v := by
    rw [hf]
    calc
      _ = a * (A * h ^ d * ‖v‖ ^ 2) := by ring
      _ ≤ a * massSq (assemble m v) := mul_le_mul_of_nonneg_left (lower v) ha.le
      _ ≤ _ := coercive _ (assemble_field m v)
  have hup (v w : EuclideanSpace ℝ J) : |F v w| ≤ 2 * (B * h ^ d) * ‖v‖ * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact hbound v w
  have hh := m.step
  obtain ⟨L, hL, hcond⟩ := conditionNumber
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ J)) F
    (a := a * A * h ^ d) (b := 2 * (B * h ^ d)) (m := 1) (M := 1) (t := 1)
    (by positivity) (by positivity) one_pos one_pos one_pos hlow hup
    (by simp) (by simp)
  have hrep := matrix_representation ρ m L (fun v w => (hL v w).trans (hf v w))
  obtain ⟨hu, he⟩ := matrix_inverse _ L hrep
  refine ⟨hu, he.trans_le (hcond.trans_eq ?_)⟩
  rw [mul_one, mul_one, ← mul_assoc 2 B, mul_div_mul_right _ _ (pow_ne_zero d hh.ne')]

-- claim: N7-result-4@1
/-- Theorem 4.5 and Remark 4.2. At a fixed kernel and domain radius,
one constant bounds the spectral condition number of (3.4) simultaneously
for every finite shape-regular quasi-uniform P1 triangulation with the
same inradius ratio b. The nodal norm estimates, the lower form bound
and the inverse are all derived. No bound uniform in the horizon is used. -/
theorem fixedKernelBound [NeZero d] (hk : Kernel δ γ ρ) (R : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (J T : Type) [Fintype J] [Fintype T] [DecidableEq J] (h : ℝ)
        (m : Mesh d J T R b h), IsUnit (stiffnessMatrix ρ m) ∧
          ‖stiffnessMatrix ρ m‖ * ‖(stiffnessMatrix ρ m)⁻¹‖ ≤ C := by
  obtain ⟨a, ha, hc⟩ := form_lower hk R
  let A := (b/4) ^ d * unitVolume d / (4 * (d+1 : ℝ))
  let B := (2 : ℝ) ^ d * unitVolume d
  have hv := unitVolume_pos (d := d)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨2 * B / (a * A), by positivity, ?_⟩
  intro J T _ _ _ h m
  exact condition_from_form hk m ha hA hB hc (nodal_lower m hb) (nodal_upper m)

#print axioms matrix_representation
#print axioms matrix_inverse
#print axioms fixedKernelBound

end NonLocalLib.Application.N7.FixedKernel
