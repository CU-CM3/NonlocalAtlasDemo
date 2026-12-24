module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Distribution kernels supported at a point

A derivative of a Dirac mass is evaluated on smooth tests as a distribution.
For differences with a nonzero constant tail we also give its local formula
on smooth germs. The second-order kernel is defined independently.
-/

@[expose] public section

noncomputable section

open TopologicalSpace InnerProductSpace
open scoped Distributions LineDeriv Laplacian

namespace NonLocalLib.Kernel.DiracKernel

abbrev Test (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : Opens E), ℝ)

abbrev Dist (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓'((⊤ : Opens E), ℝ)

section First

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Negative directional derivative of the point mass. -/
def kernel (x v : E) : Dist E := -∂_{v} (Distribution.delta x : Dist E)

/-- Finite jet used for smooth functions that may have a constant tail. -/
def action (x v : E) (f : E → ℝ) : ℝ := fderiv ℝ f x v

theorem test_deriv (φ : Test E) (x v : E) :
    (∂_{v} φ) x = action x v φ := by
  change (TestFunction.lineDerivCLM ℝ v φ : Test E) x = _
  rw [TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le φ le_top]
  rfl

theorem kernel_apply (x v : E) (φ : Test E) :
    kernel x v φ = action x v φ := by
  change -((∂_{v} (Distribution.delta x : Dist E)) φ) = _
  rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.delta_apply,
    neg_neg, test_deriv]

/-- Subtracting the base value before testing has no effect on the derivative. -/
theorem centered (x v : E) (φ : Test E) :
    action x v (fun y => φ y - φ x) = kernel x v φ := by
  rw [kernel_apply, action, fderiv_sub_const]
  rfl

theorem reversed (x v : E) (φ : Test E) :
    action x v (fun y => φ x - φ y) = -kernel x v φ := by
  rw [kernel_apply, action, fderiv_const_sub]
  rfl

/-- Apply the point kernels to a test, then pair the resulting function
with an arbitrary distribution. The sign is that of the weak derivative. -/
theorem weak_action (T : Dist E) (φ : Test E) (v : E) :
    (∂_{v} T) φ = -T (∂_{v} φ) ∧
    ∀ x, kernel x v φ = (∂_{v} φ) x := by
  constructor
  · rw [Distribution.lineDerivOp_apply_apply, map_neg]
  · intro x
    rw [kernel_apply, test_deriv]

/-- The diagonal derivative has contributions from both independent slots. -/
theorem diagonal {f : E × E → ℝ} {x : E} (hf : DifferentiableAt ℝ f (x, x)) (v : E) :
    action x v (fun y => f (y, x) + f (x, y)) =
      fderiv ℝ (fun y => f (y, y)) x v := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  have hc := hasFDerivAt_const (𝕜 := ℝ) x x
  have h₁ := hf.hasFDerivAt.comp (f := fun y => (y, x)) x (hi.prodMk hc)
  have h₂ := hf.hasFDerivAt.comp (f := fun y => (x, y)) x (hc.prodMk hi)
  have h₃ := hf.hasFDerivAt.comp (f := fun y => (y, y)) x (hi.prodMk hi)
  change fderiv ℝ ((f ∘ fun y => (y, x)) + (f ∘ fun y => (x, y))) x v =
    fderiv ℝ (f ∘ fun y => (y, y)) x v
  rw [(h₁.add h₂).fderiv, h₃.fderiv]
  change fderiv ℝ f (x, x) (v, 0) + fderiv ℝ f (x, x) (0, v) =
    fderiv ℝ f (x, x) (v, v)
  rw [← map_add]
  simp

/-- Restriction and exchange in the two arguments preserve the test space. -/
def symmetricSlice (φ : Test (E × E)) (x : E) : Test E := by
  have h₁ : HasCompactSupport (fun y => φ (y, x)) :=
    HasCompactSupport.of_support_subset_isCompact (φ.hasCompactSupport.image continuous_fst)
      (fun y hy => ⟨(y, x), subset_tsupport φ hy, rfl⟩)
  have h₂ : HasCompactSupport (fun y => φ (x, y)) :=
    HasCompactSupport.of_support_subset_isCompact (φ.hasCompactSupport.image continuous_snd)
      (fun y hy => ⟨(x, y), subset_tsupport φ hy, rfl⟩)
  exact ⟨fun y => φ (y, x) + φ (x, y),
    (φ.contDiff.comp (contDiff_id.prodMk contDiff_const)).add
      (φ.contDiff.comp (contDiff_const.prodMk contDiff_id)), h₁.add h₂, Set.subset_univ _⟩

theorem diagonal_kernel (φ : Test (E × E)) (x v : E) :
    kernel x v (symmetricSlice φ x) = fderiv ℝ (fun y => φ (y, y)) x v := by
  rw [kernel_apply]
  exact diagonal ((φ.contDiff.differentiable (by simp)).differentiableAt) v

end First

section Second

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]

/-- One half of the distributional Laplacian of a point mass, given in a frame. -/
def halfLaplacian (b : OrthonormalBasis ι ℝ E) (x : E) : Dist E :=
  (2 : ℝ)⁻¹ • ∑ i, ∂_{b i} (∂_{b i} (Distribution.delta x : Dist E))

omit [FiniteDimensional ℝ E] in
theorem second_test (φ : Test E) (x v : E) :
    (∂_{v} (∂_{v} φ)) x = iteratedFDeriv ℝ 2 φ x ![v, v] := by
  rw [test_deriv, iteratedFDeriv_two_apply]
  have h : (fun y : E => (∂_{v} φ) y) = fun y => fderiv ℝ φ y v :=
    funext fun y => test_deriv φ y v
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (φ.contDiff.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  change fderiv ℝ (fun y : E => (∂_{v} φ) y) x v = _
  rw [h, fderiv_clm_apply (u := fun _ : E => v) hd (differentiableAt_const v)]
  simp

theorem halfLaplacian_apply (b : OrthonormalBasis ι ℝ E) (x : E) (φ : Test E) :
    halfLaplacian b x φ = (2 : ℝ)⁻¹ * Δ (⇑φ) x := by
  rw [halfLaplacian, laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp [Distribution.lineDerivOp_apply_apply, second_test, smul_eq_mul]

/-- The action on a centered test can be computed by removing its constant tail. -/
theorem halfLaplacian_centered (b : OrthonormalBasis ι ℝ E) (x : E) (φ : Test E) :
    (2 : ℝ)⁻¹ * Δ (fun y => φ y - φ x) x = halfLaplacian b x φ := by
  have h : ContDiffAt ℝ 2 (⇑φ) x := (φ.contDiff.of_le (by simp)).contDiffAt
  change (2 : ℝ)⁻¹ * Δ ((⇑φ - fun _ : E => φ x) : E → ℝ) x = _
  rw [h.laplacian_sub contDiffAt_const, laplacian_const, Pi.zero_apply, sub_zero,
    halfLaplacian_apply]

end Second

end NonLocalLib.Kernel.DiracKernel
