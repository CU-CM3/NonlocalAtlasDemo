module

public import NonlocalKernel.Convergence
public import NonlocalKernel.Variational
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# N2 · Tian & Du (2014), selected proof steps

Read n as an arbitrary path in the parameter space. H is the common
pivot space and V is a space of tests. The forms below are evaluated
only on the path and tests specified in each result. Compactness,
consistency and density must still be established for each PDE.
A joint result requires the hypotheses along every path in its scope.
-/

public section

open Filter Topology NonlocalKernel

namespace Applications.N2

variable {H V : Type*} [NormedAddCommGroup H]

-- claim: N2-theorem-2-5@1
/-- Compactness and identification of the limit, p. 1645.
    The limit weak equation has at most one admissible solution.
    Compactness and consistency on each admissible path are inputs. -/
theorem compactLimit (u : ℕ → H) (target : H) (D : Set H)
    (tests : Set V) (a : ℕ → H → V → ℝ) (a₀ : H → V → ℝ) (rhs : V → ℝ)
    (compact : CompactAlong u D)
    (consistent : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∀ w ∈ D, Tendsto (u ∘ φ) atTop (𝓝 w) →
      ∀ v ∈ tests, Tendsto (fun n => a (φ n) (u (φ n)) v) atTop (𝓝 (a₀ w v)))
    (equation : ∀ v ∈ tests, Tendsto (fun n => a n (u n) v) atTop (𝓝 (rhs v)))
    (unique : ∀ w ∈ D, (∀ v ∈ tests, a₀ w v = rhs v) → w = target) :
    Tendsto u atTop (𝓝 target) := by
  exact compact.tendsto_of_tests target tests a a₀ rhs consistent equation unique

#print axioms compactLimit

section Energy

variable [NormedSpace ℝ H]

-- claim: N2-theorem-2-6@1
/-- Céa's estimate and convergence, pp. 1645–1646. Here H is the
    fixed energy space. We start from both variational equations.
    The estimate uses coercivity and boundedness. Convergence also needs
    conforming approximants for the particular exact solution. -/
theorem cea (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (rhs : H → ℝ)
    (u : H) (uh : ℕ → H) (W : ℕ → Submodule ℝ H)
    (c₁ c₂ : ℝ) (pos₁ : 0 < c₁) (pos₂ : 0 < c₂)
    (coercive : ∀ x, c₁ * ‖x‖ ^ 2 ≤ a x x)
    (bounded : ∀ x y, |a x y| ≤ c₂ * ‖x‖ * ‖y‖)
    (exactEq : ∀ v, a u v = rhs v)
    (conforming : ∀ n, uh n ∈ W n)
    (discreteEq : ∀ n, ∀ v ∈ W n, a (uh n) v = rhs v)
    (approx : ∃ v : ℕ → H, (∀ n, v n ∈ W n) ∧ Tendsto v atTop (𝓝 u)) :
    (∀ n, ‖uh n - u‖ ≤ c₂ / c₁ * ⨅ v : W n, ‖(v : H) - u‖) ∧
      Tendsto uh atTop (𝓝 u) := by
  exact Variational.cea_converges a rhs u uh W c₁ c₂ pos₁ pos₂ coercive bounded
    exactEq conforming discreteEq approx

#print axioms cea

-- claim: N2-theorem-2-7@1
/-- Fixed mesh, pp. 1646–1647. Split the tested form into the
    value at a cluster point and a remainder as in (2.12)–(2.13).
    Admissibility of cluster points in the local trial space and
    vanishing of the remainder are additional hypotheses here. -/
theorem fixedMesh (u : ℕ → H) (target : H) (W : Submodule ℝ H)
    (a : ℕ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (a₀ : H → H → ℝ) (rhs : H → ℝ)
    (compact : CompactAlong u W)
    (forms : ∀ w ∈ W, ∀ v ∈ W, Tendsto (fun n => a n w v) atTop (𝓝 (a₀ w v)))
    (vanish : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∀ w ∈ W, Tendsto (u ∘ φ) atTop (𝓝 w) →
      ∀ v ∈ W, Tendsto (fun n => a (φ n) (u (φ n) - w) v) atTop (𝓝 0))
    (solve : ∀ n, ∀ v ∈ W, a n (u n) v = rhs v)
    (unique : ∀ w ∈ W, (∀ v ∈ W, a₀ w v = rhs v) → w = target) :
    Tendsto u atTop (𝓝 target) := by
  refine compactLimit u target W W (fun n w v => a n w v) a₀ rhs compact ?_ ?_ unique
  · intro φ hφ w hw lim v hv
    have step := (vanish φ hφ w hw lim v hv).add ((forms w hw v hv).comp hφ)
    simpa only [map_sub, LinearMap.sub_apply, Function.comp_apply, sub_add_cancel,
      zero_add] using step
  · intro v hv
    simp_rw [fun n => solve n v hv]
    exact tendsto_const_nhds

#print axioms fixedMesh

end Energy

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

-- claim: N2-theorem-2-9@1
/-- Joint limit along the given path, pp. 1647–1648. Bound the cost of
    replacing each fixed test by discrete tests, then identify all
    cluster points. The test bound packages stability and embedding.
    Compactness, consistency and approximation are required along
    this path. No condition on a parameter ratio is imposed. -/
theorem jointLimit (u : ℕ → H) (target : H) (D : Set H)
    (tests : Set V) (W : ℕ → Submodule ℝ V)
    (a : ℕ → H → V →ₗ[ℝ] ℝ) (a₀ : H → V → ℝ) (rhs : V →L[ℝ] ℝ)
    (compact : CompactAlong u D)
    (consistent : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∀ w ∈ D, Tendsto (u ∘ φ) atTop (𝓝 w) →
      ∀ v ∈ tests, Tendsto (fun n => a (φ n) (u (φ n)) v) atTop (𝓝 (a₀ w v)))
    (bound : ∃ C : ℝ, ∀ n v, ‖a n (u n) v‖ ≤ C * ‖v‖)
    (dense : ∀ v ∈ tests, ∃ t : ℕ → V, (∀ n, t n ∈ W n) ∧ Tendsto t atTop (𝓝 v))
    (solve : ∀ n, ∀ t ∈ W n, a n (u n) t = rhs t)
    (unique : ∀ w ∈ D, (∀ v ∈ tests, a₀ w v = rhs v) → w = target) :
    Tendsto u atTop (𝓝 target) := by
  refine compactLimit u target D tests (fun n w v => a n w v) a₀ rhs compact consistent ?_ unique
  intro v hv
  obtain ⟨C, hC⟩ := bound
  obtain ⟨t, ht, lim⟩ := dense v hv
  exact tendsto_of_approximating_tests (fun n => a n (u n)) rhs hC lim
    (fun n => solve n (t n) (ht n))

#print axioms jointLimit

-- claim: N2-theorem-3-8@1
/-- Scalar P1 route, p. 1652. Assume interpolation on a sufficient
    set of smooth tests. Extra discrete functions do not obstruct this
    argument provided the enlarged method retains compactness and stability.
    The interpolation estimate itself is an input. -/
theorem continuousP1 (u : ℕ → H) (target : H) (D : Set H)
    (tests : Set V) (P₁ W : ℕ → Submodule ℝ V)
    (a : ℕ → H → V →ₗ[ℝ] ℝ) (a₀ : H → V → ℝ) (rhs : V →L[ℝ] ℝ)
    (compact : CompactAlong u D)
    (consistent : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∀ w ∈ D, Tendsto (u ∘ φ) atTop (𝓝 w) →
      ∀ v ∈ tests, Tendsto (fun n => a (φ n) (u (φ n)) v) atTop (𝓝 (a₀ w v)))
    (bound : ∃ C : ℝ, ∀ n v, ‖a n (u n) v‖ ≤ C * ‖v‖)
    (h : ℕ → ℝ) (refineMesh : Tendsto h atTop (𝓝 0))
    (enrich : ∀ n, P₁ n ≤ W n)
    (interpolate : ∀ v ∈ tests, ∃ (t : ℕ → V) (C : ℝ),
      ∀ n, t n ∈ P₁ n ∧ ‖t n - v‖ ≤ C * h n)
    (solve : ∀ n, ∀ t ∈ W n, a n (u n) t = rhs t)
    (unique : ∀ w ∈ D, (∀ v ∈ tests, a₀ w v = rhs v) → w = target) :
    Tendsto u atTop (𝓝 target) := by
  refine jointLimit u target D tests W a a₀ rhs compact consistent bound ?_ solve unique
  intro v hv
  obtain ⟨t, C, ht⟩ := interpolate v hv
  refine ⟨t, fun n => enrich n (ht n).1, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (ht n).2)
  simpa only [mul_zero] using refineMesh.const_mul C

#print axioms continuousP1

-- claim: N2-theorem-3-11@1
/-- Fixed mesh, p. 1654. Represent the same finite-dimensional trial
    space with two norms. Convergence in the pivot norm implies
    convergence in the energy norm by continuity of the change of norm.
    Pivot convergence is an input. No uniform estimate across meshes follows. -/
theorem energyOnFixedSpace [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (sameTrialSpace : H ≃ₗ[ℝ] V) (u : ℕ → H) (target : H)
    (pivot : Tendsto u atTop (𝓝 target)) :
    Tendsto (fun n => ‖sameTrialSpace (u n) - sameTrialSpace target‖) atTop (𝓝 0) := by
  have continuous := sameTrialSpace.toLinearMap.continuous_of_finiteDimensional
  exact tendsto_iff_norm_sub_tendsto_zero.mp ((continuous.tendsto target).comp pivot)

#print axioms energyOnFixedSpace

-- claim: N2-theorem-3-12@1
/-- Admissibility on a fixed mesh, pp. 1654–1656. In the special
    case of eventual membership in each fixed trial space, every
    compactness limit belongs to the intersection. This extra condition
    is not inferred from P1 inclusion.
    The unrestricted statement still requires a separate argument. -/
theorem intersectionLimit [NormedSpace ℝ H] {I : Type*}
    (u : ℕ → H) (D : Set H) (W : I → Submodule ℝ H)
    [∀ i, FiniteDimensional ℝ (W i)]
    (compact : CompactAlong u D)
    (eventual : ∀ i, ∀ᶠ n in atTop, u n ∈ W i) :
    CompactAlong u {w | w ∈ D ∧ ∀ i, w ∈ W i} := by
  exact compact.restrict (fun i => (W i : Set H))
    (fun i => (W i).isClosed_of_finiteDimensional) eventual

#print axioms intersectionLimit

-- claim: N2-theorem-3-13@1
/-- Piecewise constants, p. 1656. A positive-power residual estimate
    on fixed tests suffices on paths with h/δ → 0. Its derivation from
    fractional projection and kernel moment bounds remains open here.
    No integrability for singular kernels is inferred. -/
theorem cellRatio {T : Type*} (u : ℕ → H) (target : H) (D : Set H)
    (tests : Set T) (a : ℕ → H → T → ℝ) (a₀ : H → T → ℝ) (rhs : T → ℝ)
    (compact : CompactAlong u D)
    (consistent : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∀ w ∈ D, Tendsto (u ∘ φ) atTop (𝓝 w) →
      ∀ v ∈ tests, Tendsto (fun n => a (φ n) (u (φ n)) v) atTop (𝓝 (a₀ w v)))
    (h δ : ℕ → ℝ) (positive : ∀ n, 0 < δ n)
    (ratio : Tendsto (fun n => h n / δ n) atTop (𝓝 0))
    (residual : ∀ v ∈ tests, ∃ C p : ℝ, 0 < p ∧
      ∀ n, 0 < δ n → ‖a n (u n) v - rhs v‖ ≤ C * (h n / δ n) ^ p)
    (unique : ∀ w ∈ D, (∀ v ∈ tests, a₀ w v = rhs v) → w = target) :
    Tendsto u atTop (𝓝 target) := by
  refine compactLimit u target D tests a a₀ rhs compact consistent ?_ unique
  intro v hv
  obtain ⟨C, p, hp, bound⟩ := residual v hv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => bound n (positive n))
  simpa only [Real.zero_rpow hp.ne', mul_zero] using
    (ratio.rpow_const (Or.inr hp.le)).const_mul C

#print axioms cellRatio

-- claim: N2-theorem-4-5@1
/-- Vector P1 route, p. 1659. Assemble scalar test approximations
    in every coordinate, then pass to the joint limit for the coupled
    form. No decoupling of the displacement equation is assumed.
    Material-dependent stability and consistency remain inputs. -/
theorem vectorP1 {ι : Type*} [Fintype ι]
    (u : ℕ → H) (target : H) (D : Set H)
    (tests : Set (ι → V)) (P₁ : ℕ → Submodule ℝ V)
    (W : ℕ → Submodule ℝ (ι → V))
    (a : ℕ → H → (ι → V) →ₗ[ℝ] ℝ) (a₀ : H → (ι → V) → ℝ) (rhs : (ι → V) →L[ℝ] ℝ)
    (compact : CompactAlong u D)
    (consistent : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∀ w ∈ D, Tendsto (u ∘ φ) atTop (𝓝 w) →
      ∀ v ∈ tests, Tendsto (fun n => a (φ n) (u (φ n)) v) atTop (𝓝 (a₀ w v)))
    (bound : ∃ C : ℝ, ∀ n v, ‖a n (u n) v‖ ≤ C * ‖v‖)
    (enrich : ∀ n (t : ι → V), (∀ i, t i ∈ P₁ n) → t ∈ W n)
    (scalar : ∀ v ∈ tests, ∀ i, ∃ t : ℕ → V, (∀ n, t n ∈ P₁ n) ∧ Tendsto t atTop (𝓝 (v i)))
    (solve : ∀ n, ∀ t ∈ W n, a n (u n) t = rhs t)
    (unique : ∀ w ∈ D, (∀ v ∈ tests, a₀ w v = rhs v) → w = target) :
    Tendsto u atTop (𝓝 target) := by
  refine jointLimit u target D tests W a a₀ rhs compact consistent bound ?_ solve unique
  intro v hv
  choose t ht lim using scalar v hv
  exact ⟨fun n i => t i n, fun n => enrich n _ (fun i => ht i n), tendsto_pi_nhds.mpr lim⟩

#print axioms vectorP1

end Applications.N2
