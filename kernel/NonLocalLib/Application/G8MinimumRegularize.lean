module

public import NonLocalLib.Application.G8MinimumSufficiency
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mollification of values and first derivatives at a common scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

open scoped Convolution
open ContinuousLinearMap

variable [μ.IsAddHaarMeasure]

theorem joint_approx (μ : Measure E) [μ.IsAddHaarMeasure]
    (hb : Bornology.IsBounded Ω) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hk : HasCompactSupport f) {δ : ℝ} (hd : 0 < δ) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ Ω, |f x - g x| ≤ δ ∧
      ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ δ := by
  let K := cthickening 1 (closure Ω)
  have hc : IsCompact K := hb.isCompact_closure.cthickening
  have hd' := hf.continuous_fderiv one_ne_zero
  have h₁ := hc.uniformContinuousOn_of_continuous hf.continuous.continuousOn
  have h₂ := hc.uniformContinuousOn_of_continuous hd'.continuousOn
  obtain ⟨d₁,hd₁,H₁⟩ := Metric.uniformContinuousOn_iff.mp h₁ δ hd
  obtain ⟨d₂,hd₂,H₂⟩ := Metric.uniformContinuousOn_iff.mp h₂ δ hd
  let d := min 1 (min d₁ d₂)
  have hp : 0 < d := lt_min one_pos (lt_min hd₁ hd₂)
  let φ : ContDiffBump (0:E) := ⟨d/2,d,half_pos hp,half_lt_self hp⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let g := φ.normed μ ⋆[L,μ] f
  have hg : ContDiff ℝ ∞ g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left L φ.contDiff_normed
      hf.continuous.locallyIntegrable
  refine ⟨g,hg,fun x hx => ?_⟩
  have hx' : x ∈ K := self_subset_cthickening (closure Ω) (subset_closure hx)
  have hb' (y) (hy : y ∈ ball x φ.rOut) :
      y ∈ K ∧ dist y x < d₁ ∧ dist y x < d₂ := by
    have hy' : dist y x < min 1 (min d₁ d₂) := mem_ball.mp hy
    rw [lt_min_iff,lt_min_iff] at hy'
    exact ⟨mem_cthickening_of_dist_le _ x _ _ (subset_closure hx) hy'.1.le,hy'.2⟩
  constructor
  · rw [← Real.dist_eq,dist_comm]
    apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    intro y hy
    exact (H₁ y (hb' y hy).1 x hx' (hb' y hy).2.1).le
  have he : HasFDerivAt g ((φ.normed μ ⋆[L.precompR E,μ] fderiv ℝ f) x) x :=
    hk.hasFDerivAt_convolution_right L φ.continuous_normed.locallyIntegrable hf _
  rw [← dist_eq_norm,dist_comm,he.fderiv]
  apply φ.dist_normed_convolution_le hd'.aestronglyMeasurable
  intro y hy
  exact (H₂ y (hb' y hy).1 x hx' (hb' y hy).2.2).le

end NonLocalLib.Application.G8.Balls.Variational
