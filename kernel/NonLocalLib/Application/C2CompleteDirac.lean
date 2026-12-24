module

public import NonLocalLib.Application.C2CompleteOperators
public import NonLocalLib.Kernel.DiracKernel
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# C2 · Singular kernels on genuine test functions

Du, Gunzburger, Lehoucq and Zhou, Oxford manuscript dated
7 September 2011, PDF pp. 21–24 and 27. We use the sign in
the proof of (5.2), differentiating the Dirac mass in the
integrated variable. Every noncompact constant tail is localized
by a compactly supported test, and independence of the chosen
localization is proved. The Laplacian kernel is prescribed directly.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Singular
open NonLocalLib.Kernel.DiracKernel TopologicalSpace InnerProductSpace Filter
open scoped Distributions LineDeriv Laplacian RealInnerProductSpace Topology

variable {n : ℕ}

/-- The standard coordinate directions. -/
abbrev basis (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

abbrev FieldTest (n : ℕ) := 𝓓((⊤ : Opens (R n × R n)), R n)

/-- A coordinate of the given compact smooth vector field is
itself a compact smooth scalar test. -/
def coord (ν : FieldTest n) (i : Fin n) : Test (R n × R n) := by
  let p : R n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc : HasCompactSupport (fun z => ν z i) := by
    apply HasCompactSupport.of_support_subset_isCompact ν.hasCompactSupport
    intro z hz
    apply subset_tsupport ν
    intro h
    apply hz
    simp [h]
  exact ⟨fun z => ν z i, p.contDiff.comp ν.contDiff, hc, Set.subset_univ _⟩

/-- Classical Cartesian divergence. -/
def div (v : R n → R n) (x : R n) :=
  ∑ i, fderiv ℝ (fun y => v y i) x (basis n i)

-- claim: C2-P5.1@1
/-- Proposition 5.1, (5.2). Each component of the kernel
−∂_{yᵢ}δ(y−x) acts on both slices of ν, so both contributions
from differentiation of the diagonal are present. -/
theorem distribution_divergence (ν : FieldTest n) :
    (fun x => ∑ i, kernel x (basis n i) (symmetricSlice (coord ν i) x)) =
      div (fun x => ν (x,x)) := by
  funext x
  exact Finset.sum_congr rfl fun i _ => diagonal_kernel (coord ν i) x (basis n i)

/-- A smooth germ has a compactly supported representative.
The cutoff can be centered at any evaluation point. -/
theorem local_test (x : R n) {f : R n → ℝ} (h : ContDiff ℝ (⊤ : ENat) f) :
    ∃ q : Test (R n), ⇑q =ᶠ[𝓝 x] f := by
  let χ : ContDiffBump x := ⟨1,2,by norm_num,by norm_num⟩
  let q : Test (R n) := ⟨fun y => f y * χ y, h.mul χ.contDiff,
    χ.hasCompactSupport.mul_left, Set.subset_univ _⟩
  refine ⟨q, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy
  change f y * χ y = f y
  rw [hy, Pi.one_apply, mul_one]

theorem local_kernel {x : R n} {q : Test (R n)} {f : R n → ℝ}
    (h : ⇑q =ᶠ[𝓝 x] f) (v : R n) :
    kernel x v q = fderiv ℝ f x v := by
  rw [kernel_apply, action, h.fderiv_eq]

/-- The compactly supported smooth function on Ω is defined by
zero off Ω in Mathlib's test space. -/
theorem zero_extension {Ω : Opens (R n)} (u : 𝓓(Ω, ℝ)) {x : R n} (hx : x ∉ Ω) :
    u x = 0 := by
  by_contra h
  exact hx (u.tsupport_subset (subset_tsupport u h))

-- claim: C2-P5.2@1
/-- Proposition 5.2. Pairing D∗ with the constant function in
the integrated variable uses the reversed increment. Any compact
test agreeing with it near x yields the negative gradient vector. -/
theorem distribution_adjoint {Ω : Opens (R n)} (u : 𝓓(Ω, ℝ)) :
    (∀ x ∉ Ω, u x = 0) ∧ ∀ x : R n,
      (∃ q : Test (R n), ⇑q =ᶠ[𝓝 x] fun y => u x-u y) ∧
      ∀ q : Test (R n), (⇑q =ᶠ[𝓝 x] fun y => u x-u y) →
        WithLp.toLp 2 (fun i => kernel x (basis n i) q) = -gradient (⇑u) x := by
  refine ⟨fun _ hx => zero_extension u hx, fun x =>
    ⟨local_test x (contDiff_const.sub u.contDiff), ?_⟩⟩
  intro q hq
  ext i
  change kernel x (basis n i) q = -gradient (⇑u) x i
  rw [local_kernel hq, fderiv_const_sub]
  change -(fderiv ℝ (⇑u) x (basis n i)) = _
  rw [← inner_gradient_left, EuclideanSpace.inner_basisFun_real]

/-- The factor preceding the squared kernel follows before
making any singular prescription. -/
theorem composition_edge (u : Test (R n)) (x y : R n)
    (α : R n → R n → R n) (ha : ∀ p q, α q p = -α p q) :
    let D := NonLocalLib.Kernel.EdgeKernel.divergence α ha
    D.edge (D.dual (⇑u)) x y = -2 * (u y-u x) * ‖α x y‖^2 := by
  change ⟪α x y, (u x-u y) • α x y + (u y-u x) • α y x⟫ = _
  rw [ha x y, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_neg_right, real_inner_self_eq_norm_sq]
  ring

-- claim: C2-P5.4@1
/-- Proposition 5.4. In (3.1a) with ν=D∗u the two identical
terms give the factor −2 against the centered increment. Use
the prescribed half-Laplacian of a point mass, independent of
any multiplication of distributions. -/
theorem distribution_composite (u : Test (R n)) (x : R n) :
    (∀ (α : R n → R n → R n) (ha : ∀ p q, α q p = -α p q) (y : R n),
      let D := NonLocalLib.Kernel.EdgeKernel.divergence α ha
      D.edge (D.dual (⇑u)) x y = -2 * (u y-u x) * ‖α x y‖^2) ∧
    (∃ q : Test (R n), ⇑q =ᶠ[𝓝 x] fun y => u y-u x) ∧
    ∀ q : Test (R n), (⇑q =ᶠ[𝓝 x] fun y => u y-u x) →
      -2 * halfLaplacian (basis n) x q = -Δ (⇑u) x := by
  refine ⟨fun α ha y => composition_edge u x y α ha,
    local_test x (u.contDiff.sub contDiff_const), ?_⟩
  intro q hq
  rw [halfLaplacian_apply, (laplacian_congr_nhds hq).eq_of_nhds,
    ← mul_assoc, mul_assoc, halfLaplacian_centered (basis n) x u,
    halfLaplacian_apply]
  ring

/-- The derivative in z of u(x+z) at zero differentiates u at x. -/
theorem translate (u : Test (R n)) (x : R n) :
    fderiv ℝ (fun z => u (x+z)) 0 = fderiv ℝ u x := by
  have hu : DifferentiableAt ℝ (⇑u) (x+0) :=
    (u.contDiff.differentiable (by simp)).differentiableAt
  have h := hu.hasFDerivAt.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0 : R n)).const_add x)
  change fderiv ℝ (⇑u ∘ (fun z => x+z)) 0 = _
  rw [h.fderiv, add_zero]
  rfl

-- claim: C2-C5.3@1
/-- Corollary 5.3. Evaluate the sum and the reversed increment
from (5.10) against −∂ⱼδ at z=0. The action on arbitrary
distributions by transposition also gives the weak sign. -/
theorem distribution_components (u : Test (R n)) (j : Fin n) :
    (∀ x : R n,
      (∃ q : Test (R n), ⇑q =ᶠ[𝓝 0] fun z => u (x+z)+u x) ∧
      (∃ q : Test (R n), ⇑q =ᶠ[𝓝 0] fun z => u x-u (x+z)) ∧
      (∀ q : Test (R n), (⇑q =ᶠ[𝓝 0] fun z => u (x+z)+u x) →
        kernel 0 (basis n j) q = (∂_{basis n j} u) x) ∧
      (∀ q : Test (R n), (⇑q =ᶠ[𝓝 0] fun z => u x-u (x+z)) →
        kernel 0 (basis n j) q = -(∂_{basis n j} u) x)) ∧
      ∀ T : NonLocalLib.Kernel.DiracKernel.Dist (R n),
        (∂_{basis n j} T) u = -T (∂_{basis n j} u) := by
  refine ⟨?_, fun T => (weak_action T u _).1⟩
  intro x
  have h : ContDiff ℝ (⊤ : ENat) (fun z => u (x+z)) :=
    u.contDiff.comp (contDiff_const.add contDiff_id)
  refine ⟨local_test 0 (h.add contDiff_const), local_test 0 (contDiff_const.sub h), ?_, ?_⟩
  · intro q hq
    rw [local_kernel hq, fderiv_add_const, translate, test_deriv, action]
  · intro q hq
    rw [local_kernel hq, fderiv_const_sub, translate, test_deriv, action]
    rfl

#print axioms distribution_divergence
#print axioms distribution_adjoint
#print axioms distribution_composite
#print axioms distribution_components

end NonLocalLib.Application.C2Complete.Singular
