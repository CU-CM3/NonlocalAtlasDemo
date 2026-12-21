import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring

/-!
# N2 · Tian & Du (2014), selected proof steps

Read n as an arbitrary path in the parameter space. H is the common
pivot space and V is a space of tests. The forms below are evaluated
only on the path and tests specified in each result. Compactness,
consistency and density must still be established for each PDE.
沿一条给定路径证明抽象推理。对所有联合路径应用时，每条路径都要验证假设。
-/

open Filter Topology

namespace Nonlocal.N2

variable {H V : Type*} [NormedAddCommGroup H]

/-- Relative sequential compactness with admissible cluster points.
    每个趋向无穷的指标序列都有进一步收敛的序列，极限属于指定集合。 -/
def CompactAlong (u : ℕ → H) (D : Set H) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
    ∃ (ψ : ℕ → ℕ) (w : H), Tendsto ψ atTop atTop ∧ w ∈ D ∧
      Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 w)

-- claim: N2-theorem-2-5@1
/-- Compactness and identification of the limit, p. 1645.
    The limit weak equation has at most one admissible solution.
    以极限弱方程识别聚点，紧性与检验函数上的极限传递仍为前提。 -/
theorem compactLimit (u : ℕ → H) (target : H) (D : Set H)
    (tests : Set V) (a : ℕ → H → V → ℝ) (a₀ : H → V → ℝ) (rhs : V → ℝ)
    (compact : CompactAlong u D)
    (consistent : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∀ w ∈ D, Tendsto (u ∘ φ) atTop (𝓝 w) →
      ∀ v ∈ tests, Tendsto (fun n => a (φ n) (u (φ n)) v) atTop (𝓝 (a₀ w v)))
    (equation : ∀ v ∈ tests, Tendsto (fun n => a n (u n) v) atTop (𝓝 (rhs v)))
    (unique : ∀ w ∈ D, (∀ v ∈ tests, a₀ w v = rhs v) → w = target) :
    Tendsto u atTop (𝓝 target) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro U hU
  by_contra bad
  choose φ ge outside using frequently_atTop.mp (not_eventually.mp bad)
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono ge tendsto_id
  obtain ⟨ψ, w, hψ, hw, lim⟩ := compact φ hφ
  have hindex := hφ.comp hψ
  have hw' : w = target := by
    apply unique w hw
    intro v hv
    exact tendsto_nhds_unique (consistent (φ ∘ ψ) hindex w hw lim v hv)
      ((equation v hv).comp hindex)
  subst w
  obtain ⟨n, hn⟩ := (tendsto_iff_forall_eventually_mem.mp lim U hU).exists
  exact outside (ψ n) hn

#print axioms compactLimit

section Energy

variable [NormedSpace ℝ H]

-- claim: N2-theorem-2-6@1
/-- Céa's estimate and convergence, pp. 1645–1646. Here H is the
    fixed energy space. We start from both variational equations.
    固定参数，由两条变分方程推出正交性、最佳逼近界和收敛。 -/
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
  have estimate (n : ℕ) (v : H) (hv : v ∈ W n) :
      ‖uh n - u‖ ≤ c₂ / c₁ * ‖v - u‖ := by
    rw [norm_sub_rev, norm_sub_rev v]
    let e := u - uh n
    have orth : a e (v - uh n) = 0 := by
      dsimp [e]
      rw [map_sub a, LinearMap.sub_apply, exactEq,
        discreteEq n _ ((W n).sub_mem hv (conforming n)), sub_self]
    have gal : a e e = a e (u - v) := by
      calc
        _ = a e ((u - v) + (v - uh n)) := by rw [sub_add_sub_cancel]
        _ = _ := by rw [map_add, orth, add_zero]
    by_cases zero : e = 0
    · change ‖e‖ ≤ _
      rw [zero, norm_zero]
      exact mul_nonneg (div_pos pos₂ pos₁).le (norm_nonneg _)
    have step : c₁ * ‖e‖ ≤ c₂ * ‖u - v‖ := by
      apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr zero)
      calc
        _ = c₁ * ‖e‖ ^ 2 := by ring
        _ ≤ a e e := coercive e
        _ = a e (u - v) := gal
        _ ≤ |a e (u - v)| := le_abs_self _
        _ ≤ c₂ * ‖e‖ * ‖u - v‖ := bounded _ _
        _ = _ := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ pos₁, mul_comm]
    exact step
  constructor
  · intro n
    rw [mul_comm, ← div_le_iff₀ (div_pos pos₂ pos₁)]
    apply le_ciInf
    intro v
    rw [div_le_iff₀ (div_pos pos₂ pos₁), mul_comm]
    exact estimate n v v.property
  · obtain ⟨v, hv, lim⟩ := approx
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => estimate n (v n) (hv n))
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp lim).const_mul (c₂ / c₁)

#print axioms cea

-- claim: N2-theorem-2-7@1
/-- Fixed mesh, pp. 1646–1647. Split the tested form into the
    value at a cluster point and a remainder as in (2.12)–(2.13).
    此处显式要求聚点落在局部离散空间。 -/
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
    沿当前路径逼近检验函数，无需假定两个参数的比值。 -/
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
  have small : Tendsto (fun n => a n (u n) (t n - v)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hC n (t n - v))
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp lim).const_mul C
  have step := ((rhs.continuous.tendsto v).comp lim).sub small
  simpa only [map_sub, fun n => solve n _ (ht n), Function.comp_apply,
    sub_sub_cancel, sub_zero] using step

#print axioms jointLimit
-- claim: N2-theorem-3-8@1
/-- Scalar P1 route, p. 1652. Assume interpolation on a sufficient
    set of smooth tests. Extra discrete functions do not obstruct this
    argument provided the enlarged method retains compactness and stability.
    由光滑检验函数上的 P1 插值误差界得到沿路径的稠密性。 -/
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
    固定有限维空间中的范数升级步骤，不提供随网格一致的常数。 -/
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
    额外要求各固定空间最终包含序列，不能只凭 P1 包含关系推出。 -/
theorem intersectionLimit [NormedSpace ℝ H] {I : Type*}
    (u : ℕ → H) (D : Set H) (W : I → Submodule ℝ H)
    [∀ i, FiniteDimensional ℝ (W i)]
    (compact : CompactAlong u D)
    (eventual : ∀ i, ∀ᶠ n in atTop, u n ∈ W i) :
    CompactAlong u {w | w ∈ D ∧ ∀ i, w ∈ W i} := by
  intro φ hφ
  obtain ⟨ψ, w, hψ, hw, lim⟩ := compact φ hφ
  refine ⟨ψ, w, hψ, ⟨hw, ?_⟩, lim⟩
  intro i
  exact (W i).closed_of_finiteDimensional.mem_of_tendsto lim
    ((hφ.comp hψ).eventually (eventual i))

#print axioms intersectionLimit

-- claim: N2-theorem-3-13@1
/-- Piecewise constants, p. 1656. A positive-power residual estimate
    on fixed tests suffices on paths with h/δ → 0. Its derivation from
    fractional projection and kernel moment bounds remains open here.
    仅在给出残差估计后应用，不替奇异核补作可积性假设。 -/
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
    逐分量构造逼近，材料参数对应的稳定性与一致性仍需单独核实。 -/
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

end Nonlocal.N2
