module

public import NonLocalLib.Application.E6CylinderPassage
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation up to the free boundary without touching the lateral wall
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : Space E → ℝ}
local notation "ν₀" => μ.restrict Ω

open scoped Convolution Pointwise
open ContinuousLinearMap
variable {hσ : σ ∈ Ioo (0:ℝ) 2}

/-- In the ambient space, smooth both the values and the full derivative.
The supports all stay in one compact subset of the prescribed open set. -/
theorem mollify {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure] {f : X → ℝ}
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f)
    {O : Set X} (ho : IsOpen O) (hs : tsupport f ⊆ O) :
    ∃ K, IsCompact K ∧ tsupport f ⊆ K ∧ K ⊆ O ∧
      ∀ ε > (0:ℝ), ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ K ∧
        ∀ x, |g x - f x| ≤ ε ∧ ‖∇ g x - ∇ f x‖ ≤ ε := by
  obtain ⟨δ,hδ,hK⟩ := hk.isCompact.exists_cthickening_subset_open ho hs
  refine ⟨cthickening δ (tsupport f),hk.isCompact.cthickening,
    self_subset_cthickening _,hK,?_⟩
  intro ε hε
  have hd := hf.continuous_fderiv one_ne_zero
  obtain ⟨a,ha,h₁⟩ := Metric.uniformContinuous_iff.mp
    (hk.uniformContinuous_of_continuous hf.continuous) ε hε
  obtain ⟨b,hb,h₂⟩ := Metric.uniformContinuous_iff.mp
    ((hk.fderiv ℝ).uniformContinuous_of_continuous hd) ε hε
  let d := min δ (min a b)
  have hp : 0 < d := lt_min hδ (lt_min ha hb)
  let φ : ContDiffBump (0:X) := ⟨d/2,d,half_pos hp,half_lt_self hp⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let g := φ.normed ν ⋆[L,ν] f
  have hg : ContDiff ℝ ∞ g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left L φ.contDiff_normed
      hf.continuous.locallyIntegrable
  refine ⟨g,hg,?_,?_⟩
  · apply closure_minimal _ isClosed_cthickening
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := support_convolution_subset_swap L hx
    rw [φ.support_normed_eq] at hz
    apply mem_cthickening_of_dist_le _ y _ _ (subset_tsupport f hy)
    rw [dist_eq_norm,add_sub_cancel_left]
    rw [mem_ball,dist_zero_right] at hz
    exact hz.le.trans (min_le_left _ _)
  intro x
  constructor
  · rw [← Real.dist_eq]
    apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    exact fun y hy => (h₁ (lt_of_lt_of_le hy
      ((min_le_right _ _).trans (min_le_left _ _)))).le
  have he : HasFDerivAt g ((φ.normed ν ⋆[L.precompR X,ν] fderiv ℝ f) x) x :=
    hk.hasFDerivAt_convolution_right L φ.continuous_normed.locallyIntegrable hf _
  unfold _root_.gradient
  rw [← map_sub,LinearIsometryEquiv.norm_map,← dist_eq_norm,he.fderiv]
  apply φ.dist_normed_convolution_le hd.aestronglyMeasurable
  exact fun y hy => (h₂ (lt_of_lt_of_le hy
    ((min_le_right _ _).trans (min_le_right _ _)))).le

structure Regular (Ω : Set E) (u : Space E → ℝ) : Prop where
  smooth : ContDiff ℝ 1 u
  compact : HasCompactSupport u
  lateral : ∀ z ∈ tsupport u, z.ofLp.1 ∈ Ω

theorem Regular.approx (ho : IsOpen Ω) (hu : Regular Ω u) :
    ∃ K, IsCompact K ∧ tsupport u ⊆ K ∧
      ∀ ε > (0:ℝ), ∃ a : tests Ω, tsupport a.val ⊆ K ∧
        ∀ x, |a.val x - u x| ≤ ε ∧ ‖∇ a.val x - ∇ u x‖ ≤ ε := by
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  have ho' := ho.preimage P.continuous.fst
  obtain ⟨K,hK,h₁,h₂,h₃⟩ := mollify (volume : Measure (Space E)) hu.smooth hu.compact
    ho' (fun z => hu.lateral z)
  refine ⟨K,hK,h₁,fun ε hε => ?_⟩
  obtain ⟨g,hg,hg',he⟩ := h₃ ε hε
  have h : Core Ω g := ⟨hg,hK.of_isClosed_subset (isClosed_tsupport _) hg',
    fun _ hz => h₂ (hg' hz)⟩
  exact ⟨⟨g,h⟩,hg',he⟩

end NonLocalLib.Application.E6Cylinder
