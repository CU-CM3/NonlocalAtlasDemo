module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sequences

/-!
# Compactness, weak equations and pathwise convergence

All limits refer to a *specified* path or filter. In a two-parameter problem the
hypotheses must hold along each path covered by the claim. The set `D` records
which limits are admissible, for example the zero-mean energy space in a pivot
space. No topology on a parameter space is implicit.
-/

@[expose] public section

open Filter Topology

namespace NonLocalLib.Kernel

variable {ι X V : Type*} [TopologicalSpace X]

/-- Every sequence of admissible parameters approaching `l` can be refined so
its images converge to a point of `D`. Index maps need only tend to infinity. -/
def CompactAt (u : ι → X) (D : Set X) (l : Filter ι) : Prop :=
  ∀ φ : ℕ → ι, Tendsto φ atTop l →
    ∃ (ψ : ℕ → ℕ) (w : X), Tendsto ψ atTop atTop ∧ w ∈ D ∧
      Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 w)

/-- `CompactAt` along one sequence. -/
abbrev CompactAlong (u : ℕ → X) (D : Set X) := CompactAt u D atTop

namespace CompactAt

variable {u : ι → X} {D : Set X} {l : Filter ι}

/-- A standard sufficient condition for compactness along a path. -/
theorem of_isCompact [FirstCountableTopology X]
    (compact : IsCompact D) (eventual : ∀ᶠ i in l, u i ∈ D) :
    CompactAt u D l := by
  intro φ hφ
  obtain ⟨w, hw, ψ, hψ, lim⟩ := compact.tendsto_subseq' (x := u ∘ φ)
    (hφ.eventually eventual).frequently
  exact ⟨ψ, w, hψ.tendsto_atTop, hw, lim⟩

/-- A limit constraint may hold only asymptotically. Vanishing distance to
each nonempty closed set still places every limit in their intersection. -/
theorem restrict_of_infDist {Y I : Type*} [PseudoMetricSpace Y]
    {v : ι → Y} {S : Set Y} (hc : CompactAt v S l) (W : I → Set Y)
    (closed : ∀ i, IsClosed (W i)) (nonempty : ∀ i, (W i).Nonempty)
    (approx : ∀ i, Tendsto (fun n => Metric.infDist (v n) (W i)) l (𝓝 0)) :
    CompactAt v {w | w ∈ S ∧ ∀ i, w ∈ W i} l := by
  intro φ hφ
  obtain ⟨ψ, w, hψ, hw, lim⟩ := hc φ hφ
  refine ⟨ψ, w, hψ, ⟨hw, ?_⟩, lim⟩
  intro i
  apply ((closed i).mem_iff_infDist_zero (nonempty i)).mpr
  exact tendsto_nhds_unique (((Metric.continuous_infDist_pt (W i)).tendsto w).comp lim)
    ((approx i).comp (hφ.comp hψ))

/-- Restrict admissible limits using any family of eventually satisfied
closed constraints. There is no requirement of a common starting index. -/
theorem restrict {I : Type*} (hc : CompactAt u D l) (W : I → Set X)
    (closed : ∀ i, IsClosed (W i)) (eventual : ∀ i, ∀ᶠ n in l, u n ∈ W i) :
    CompactAt u {w | w ∈ D ∧ ∀ i, w ∈ W i} l := by
  intro φ hφ
  obtain ⟨ψ, w, hψ, hw, lim⟩ := hc φ hφ
  refine ⟨ψ, w, hψ, ⟨hw, ?_⟩, lim⟩
  intro i
  exact (closed i).mem_of_tendsto lim ((hφ.comp hψ).eventually (eventual i))

/-- Identify admissible subsequential limits by a predicate `P`. Only
uniqueness **inside** `D` is required, allowing a nullspace in the ambient space. -/
theorem tendsto_of_unique [l.IsCountablyGenerated] (hc : CompactAt u D l)
    (target : X) (P : X → Prop)
    (identify : ∀ φ : ℕ → ι, Tendsto φ atTop l →
      ∀ w ∈ D, Tendsto (u ∘ φ) atTop (𝓝 w) → P w)
    (unique : ∀ w ∈ D, P w → w = target) :
    Tendsto u l (𝓝 target) := by
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ, w, hψ, hw, lim⟩ := hc φ hφ
  have eq := unique w hw (identify (φ ∘ ψ) (hφ.comp hψ) w hw lim)
  subst w
  exact ⟨ψ, lim⟩

/-- Identify a solution using fixed tests. Consistency is required on
convergent refinements, and the tested equation need only hold in the limit. -/
theorem tendsto_of_tests [l.IsCountablyGenerated] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (hc : CompactAt u D l)
    (target : X) (tests : Set V)
    (a : ι → X → V → Y) (a₀ : X → V → Y) (rhs : V → Y)
    (consistent : ∀ φ : ℕ → ι, Tendsto φ atTop l →
      ∀ w ∈ D, Tendsto (u ∘ φ) atTop (𝓝 w) →
      ∀ v ∈ tests, Tendsto (fun n => a (φ n) (u (φ n)) v) atTop (𝓝 (a₀ w v)))
    (equation : ∀ v ∈ tests, Tendsto (fun n => a n (u n) v) l (𝓝 (rhs v)))
    (unique : ∀ w ∈ D, (∀ v ∈ tests, a₀ w v = rhs v) → w = target) :
    Tendsto u l (𝓝 target) := by
  apply hc.tendsto_of_unique target (fun w => ∀ v ∈ tests, a₀ w v = rhs v) _ unique
  intro φ hφ w hw lim v hv
  exact tendsto_nhds_unique (consistent φ hφ w hw lim v hv) ((equation v hv).comp hφ)

end CompactAt

section Approximation

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Transfer a tested equation from moving trial functions to a fixed test.
The test functional may vary with the parameter. A uniform bound controls the
change of test, and continuity of the load controls its right side. -/
theorem tendsto_of_approximating_tests {l : Filter ι}
    (a : ι → V →ₗ[ℝ] ℝ) (rhs : V →L[ℝ] ℝ) {v : V} {t : ι → V}
    {C : ℝ} (bound : ∀ i w, ‖a i w‖ ≤ C * ‖w‖)
    (lim : Tendsto t l (𝓝 v)) (solve : ∀ i, a i (t i) = rhs (t i)) :
    Tendsto (fun i => a i v) l (𝓝 (rhs v)) := by
  have small : Tendsto (fun i => a i (t i - v)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun i => bound i (t i - v))
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp lim).const_mul C
  have step := ((rhs.continuous.tendsto v).comp lim).sub small
  simpa only [map_sub, solve, Function.comp_apply, sub_sub_cancel, sub_zero] using step

/-- Varying loads. An eventual uniform operator bound suffices to transfer
convergence for one fixed load to any family converging to it. -/
theorem tendsto_of_varying_loads {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter ι} (S : ι → V →L[ℝ] Y) {C : ℝ} {f : ι → V} {f₀ : V} {u₀ : Y}
    (bound : ∀ᶠ i in l, ‖S i‖ ≤ C)
    (fixed : Tendsto (fun i => S i f₀) l (𝓝 u₀)) (loads : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun i => S i (f i)) l (𝓝 u₀) := by
  have small : Tendsto (fun i => S i (f i - f₀)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (bound.mono (fun i hi => ((S i).le_opNorm (f i - f₀)).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _))))
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp loads).const_mul C
  simpa only [map_sub, sub_add_cancel, zero_add] using small.add fixed

end Approximation

end NonLocalLib.Kernel
