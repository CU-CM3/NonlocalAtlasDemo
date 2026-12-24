module

public import NonLocalLib.Kernel.Convergence
public import NonLocalLib.Kernel.Variational
public import NonLocalLib.Kernel.BondForm
public import NonLocalLib.Kernel.BondLimit
public import NonLocalLib.Kernel.Regional
public import NonLocalLib.Kernel.FixedTrial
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

open Filter Topology NonLocalLib.Kernel

namespace NonLocalLib.Application.N2

variable {H V : Type*} [NormedAddCommGroup H]

-- claim: N2-theorem-2-5@2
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

-- claim: N2-theorem-2-7@2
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

-- claim: N2-theorem-2-9@2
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

-- claim: N2-theorem-3-8@2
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

-- claim: N2-theorem-3-12@2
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

-- claim: N2-theorem-3-13@2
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

-- claim: N2-theorem-4-5@2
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

section SmoothTests

open MeasureTheory Module Laplacian Isotropic
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {v : E → ℝ}

-- claim: N2-proposition-3-4@1
/-- Proposition 3.4, p. 1652. For the regional integral in (3.2) prove
the principal value with scaling (3.4), the pointwise negative-Laplacian
limit and a horizon-independent bound. Tests are smooth functions on
the ambient space with compact support inside Ω. The profile assumes
measurability and the normalized second moment. Identifying any other
weak realization with this operator is outside this statement. -/
theorem smoothConsistency (o : IsOpen Ω) (p : Profile E k)
    (smooth : ContDiff ℝ ∞ v) (compact : HasCompactSupport v) (inside : tsupport v ⊆ Ω) :
    (∀ h > 0, ∀ x, Tendsto (Regional.truncated Ω k v h x)
      (𝓝[>] 0) (𝓝 (Regional.action Ω k v h x))) ∧
    (∀ x, Tendsto (fun h => Regional.action Ω k v h x) (𝓝[>] 0) (𝓝 (-(Δ v) x))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ x, |Regional.action Ω k v h x| ≤ C := by
  obtain ⟨σ, m⟩ := Regional.margin o compact inside
  obtain ⟨M, b⟩ := Horizon.bounds smooth compact
  refine ⟨fun _ hh => Regional.principal_value o.measurableSet p b m hh, ?_, ?_⟩
  · intro x
    have idlim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    apply (Horizon.limit p b (tendsto_const_nhds (x := x)) self_mem_nhdsWithin idlim).congr'
    filter_upwards [Ioo_mem_nhdsGT m.pos] with h hh
    rw [Regional.coincide p m hh.1 hh.2]
  · refine ⟨max 1 ((2 * M + 4 * M / σ ^ 2) * finrank ℝ E),
      zero_lt_one.trans_le (le_max_left _ _), fun h hh x => ?_⟩
    exact (Regional.uniform p b m hh.1 hh.2 x).trans (le_max_right _ _)

#print axioms smoothConsistency

-- claim: N2-lemma-3-5@1
/-- Lemma 3.5, p. 1652. On a bounded open set, the physical regional
principal value from Proposition 3.4 agrees with the centered operator
for all sufficiently small horizons. Prove eventual L² membership of
the error and convergence in the L² norm for smooth ambient tests
compactly supported inside Ω. No solution convergence is inferred. -/
theorem smoothL2 (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω) (p : Profile E k)
    (smooth : ContDiff ℝ ∞ v) (compact : HasCompactSupport v) (inside : tsupport v ⊆ Ω) :
    (∀ᶠ h in 𝓝[>] (0 : ℝ), MemLp (fun x => Regional.action Ω k v h x - (-(Δ v) x))
      2 (volume.restrict Ω)) ∧
    Tendsto (fun h => lpNorm (fun x => Regional.action Ω k v h x - (-(Δ v) x))
      2 (volume.restrict Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr bounded.measure_lt_top.ne
  obtain ⟨σ, m⟩ := Regional.margin o compact inside
  obtain ⟨M, b⟩ := Horizon.bounds smooth compact
  constructor
  · filter_upwards [Ioo_mem_nhdsGT m.pos] with h hh
    rw [Regional.coincide p m hh.1 hh.2]
    exact (Horizon.lp_rate p b hh.1 (volume.restrict Ω) (q := 2) (by norm_num) (by simp)).1
  · apply (Horizon.lp_limit p b (volume.restrict Ω) (q := 2) (by norm_num) (by simp)).congr'
    filter_upwards [Ioo_mem_nhdsGT m.pos] with h hh
    rw [Regional.coincide p m hh.1 hh.2]

#print axioms smoothL2

end SmoothTests

section VolumeConstraints

open MeasureTheory Set BondScale Isotropic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ}

-- claim: N2-lemma-3-2@1
/-- Lemma 3.2, p. 1651. Derive a uniform Poincaré estimate for all
positive horizons up to one. The measurable representative is extended
by zero outside the bounded region. Finiteness means integrability of
the nonnegative energy density in displacement coordinates. The result
uses the two-point form with only the source point restricted, as in
(3.7). Identifying other function-space realizations is separate. -/
theorem volumePoincare (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ u : E → ℝ,
      Square u → (∀ x ∉ Ω, u x = 0) → Integrable (density Ω u k δ) →
        mass u ≤ C * ballForm Ω u k δ := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, pos, estimate⟩ := exterior_poincare o.measurableSet bounded core p.measurable
  refine ⟨C, pos, fun δ hδ u hu outside finite => ?_⟩
  rw [← exterior_eq_ballForm o.measurableSet hu core p.measurable p.cutoff hδ.1 finite]
  exact estimate δ hδ u hu outside finite

#print axioms volumePoincare

-- claim: N2-lemma-3-3@2
/-- Lemma 3.3, p. 1651. Under a common finite energy bound prove compact
L² closure and classify every cluster point by vanishing outside Ω and
global L² weak first derivatives. The common bound is finite, stronger
than a literal upper bound by infinity in the printed display. The
equivalence of this zero-extension characterization with the H¹₀
closure definition on the intended boundary class remains separate. -/
theorem volumeCompact (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (δ : ℕ → ℝ) (pos : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0))
    (w : ℕ → E → ℝ) (hw : ∀ n, Square (w n)) (outside : ∀ n x, x ∉ Ω → w n x = 0)
    (finite : ∀ n, Integrable (density Ω (w n) k (δ n)))
    {M : ℝ} (bound : ∀ n, ballForm Ω (w n) k (δ n) ≤ M) :
    IsCompact (closure (range (fun n => (hw n).asLp))) ∧
      ∀ g, MapClusterPt g atTop (fun n => (hw n).asLp) →
        FirstOrder univ g ∧ ∀ᵐ x ∂volume, x ∉ Ω → g x = 0 := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, hC, control⟩ := volumePoincare o bounded p mono
  have mass_bound : ∀ᶠ n in atTop, mass (w n) ≤ C * M := by
    filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    exact (control _ ⟨pos n, hn.le⟩ _ (hw n) (outside n) (finite n)).trans
      (mul_le_mul_of_nonneg_left (bound n) hC.le)
  have full (n : ℕ) := exterior_compare o.measurableSet (hw n) (outside n) core
    p.measurable (pos n) (finite n)
  apply compact_first (regular_space o.measurableSet bounded) isOpen_univ convex_univ
    core pos lim hw outside (fun n => (full n).1) mass_bound (P := 2 * M)
  intro n
  apply (full n).2.trans
  rw [exterior_eq_ballForm o.measurableSet (hw n) core p.measurable p.cutoff (pos n) (finite n)]
  exact mul_le_mul_of_nonneg_left (bound n) zero_le_two

#print axioms volumeCompact

end VolumeConstraints

section HilbertPaths

open scoped RealInnerProductSpace

variable {X Y : Type*} {E : ℕ → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]

-- claim: N2-theorem-2-5@2
/-- Theorem 2.5, p. 1645. Construct both weak solutions by Lax–Milgram
and prove the uniform energy bound and strong pivot limit. A path
supplies the embeddings, form bounds, symmetric test representation,
moving dual consistency and compactness of bounded energy sequences.
The conclusion is along that path. These assumptions must be verified
along every path for the full parameter limit. -/
theorem continuousSolutions [CompleteSpace Y] [∀ n, CompleteSpace (E n)]
    (P : VariationalPath X Y E) (f : X) :
    (∀ n v, P.form n (P.state f n) v = ⟪f, P.embed n v⟫) ∧
    (∀ n, ‖P.state f n‖ ≤ ‖f‖ * P.M / P.c) ∧
    Tendsto (fun n => P.embed n (P.state f n)) atTop (𝓝 (P.terminal (P.target f))) :=
  ⟨P.state_apply f, fun n => P.stability f _ (P.state_apply f n _), P.state_limit f⟩

#print axioms continuousSolutions

-- claim: N2-theorem-2-6@1
/-- Theorem 2.6, pp. 1645–1646. For a fixed energy space construct the
continuous and Galerkin solutions. Derive the best-approximation estimate
and convergence from conforming approximation on the chosen mesh path.
An approximating sequence on a different path would not suffice. -/
theorem fixedModel [CompleteSpace X] (B : X →L[ℝ] X →L[ℝ] ℝ) (co : IsCoercive B)
    (W : ℕ → Submodule ℝ X) [∀ n, CompleteSpace (W n)] (f : StrongDual ℝ X)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (lower : ∀ u, c * ‖u‖ ^ 2 ≤ B u u)
    (upper : ∀ u v, |B u v| ≤ C * ‖u‖ * ‖v‖)
    (approx : ∀ u : X, ∃ t : ℕ → X, (∀ n, t n ∈ W n) ∧ Tendsto t atTop (𝓝 u)) :
    (∀ n, ‖(Variational.galerkin B co (W n) f : X) - Variational.solve B co f‖ ≤
      C / c * Metric.infDist (Variational.solve B co f) (W n : Set X)) ∧
    Tendsto (fun n => (Variational.galerkin B co (W n) f : X)) atTop
      (𝓝 (Variational.solve B co f)) := by
  refine ⟨fun n => Variational.galerkin_bound B co (W n) f hc hC lower upper,
    Variational.galerkin_converges B co W f hc hC lower upper ?_⟩
  obtain ⟨t, ht, lim⟩ := approx (Variational.solve B co f)
  apply squeeze_zero (fun _ => Metric.infDist_nonneg)
    (fun n => Metric.infDist_le_dist_of_mem (ht n))
  simpa only [dist_self] using (tendsto_const_nhds (x := Variational.solve B co f)).dist lim

#print axioms fixedModel

-- claim: N2-theorem-2-7@2
/-- Theorem 2.7, pp. 1646–1647. Construct Galerkin solutions in varying
trial spaces and pass to the fixed-mesh limit using (2.12) and (2.13).
This proof additionally assumes sequential membership of bounded
trial limits in the terminal trial space. It does not derive this
condition from the set intersection (2.11). -/
theorem fixedTrialLimit (P : VariationalPath X Y E)
    (W : ∀ n, Submodule ℝ (E n)) (U : Submodule ℝ Y)
    [∀ n, CompleteSpace (W n)] [CompleteSpace U] (f : X)
    (common : ∀ v ∈ U, ∀ n, P.includeTest n v ∈ W n)
    (admissible : P.ClosedLimit W U)
    (forms : ∀ u ∈ U, ∀ v ∈ U, Tendsto
      (fun n => P.form n (P.includeTest n u) (P.includeTest n v))
      atTop (𝓝 (P.limitForm u v)))
    (vanish : P.Vanishes W U) :
    Tendsto (fun n => P.embed n (P.trial W f n)) atTop (𝓝 (P.terminal (P.terminalTrial U f))) :=
  P.fixed W U f common admissible forms vanish

#print axioms fixedTrialLimit

-- claim: N2-theorem-2-9@2
/-- Theorem 2.9, pp. 1647–1648. On a prescribed simultaneous path,
construct the Galerkin solutions and prove convergence directly from
the path hypotheses and (2.6) for its dense tests. This uses
approximation on that path. There is no restriction on the ratio
between the horizon and the mesh. NonLocalLib.Application must still establish
the path hypotheses in the relevant energy spaces. -/
theorem jointSolutions [CompleteSpace Y] (P : VariationalPath X Y E)
    (W : ∀ n, Submodule ℝ (E n)) [∀ n, CompleteSpace (W n)] (f : X)
    (approx : ∀ v ∈ P.tests, ∃ t : ℕ → Y, (∀ n, P.includeTest n (t n) ∈ W n) ∧
      Tendsto t atTop (𝓝 v)) :
    (∀ n, ∀ v ∈ W n, P.form n (P.trial W f n) v = ⟪f, P.embed n v⟫) ∧
    (∀ n, ‖P.trial W f n‖ ≤ ‖f‖ * P.M / P.c) ∧
    Tendsto (fun n => P.embed n (P.trial W f n)) atTop (𝓝 (P.terminal (P.target f))) :=
  ⟨P.trial_apply W f, P.trial_stable W f, P.trial_limit W f (P.approximates_of_terminal W approx)⟩

#print axioms jointSolutions

end HilbertPaths

end NonLocalLib.Application.N2
