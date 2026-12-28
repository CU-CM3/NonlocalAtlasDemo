module

public import NonLocalLib.Application.H4FifthUniformSeries
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# From finite elliptic estimates to the boundary derivative of a series
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes
namespace Spatial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} [CompactSpace K] {μ : ℕ → ℝ}
  {φ : ℕ → E → ℝ} {G : ℕ → E → (E →L[ℝ] ℝ)}
  {x y : K → V} {c : ℕ → ℝ}

def partialGradient (G : ℕ → E → (E →L[ℝ] ℝ)) (c : ℕ → ℝ) (N : ℕ) (z : E) :=
  ∑ n ∈ Finset.range N, c n • G n z

def partialSource (μ : ℕ → ℝ) (φ : ℕ → E → ℝ) (c : ℕ → ℝ) (N : ℕ) (z : E) :=
  ∑ n ∈ Finset.range N, -μ n * (c n * φ n z)

/-- A finite-dimensional a priori estimate. Differences of modal
polynomials have their gradients controlled by their source in
the uniform norm. Only finite sums occur in the estimate. -/
structure Estimate (K : Set E) (μ : ℕ → ℝ) (φ : ℕ → E → ℝ)
    (G : ℕ → E → (E →L[ℝ] ℝ)) : Prop where
  continuous : ∀ n, ContinuousOn (G n) K
  derivative : ∀ n z, z ∈ interior K → HasFDerivAt (φ n) (G n z) z
  bound : ∃ C : ℝ, 0 < C ∧ ∀ c m n δ, 0 < δ →
    (∀ z ∈ K, dist (partialSource μ φ c m z) (partialSource μ φ c n z) < δ) →
    ∀ z ∈ K, dist (partialGradient G c m z) (partialGradient G c n z) ≤ C * δ

namespace Estimate

variable (h : Estimate K μ φ G)
include h

theorem cauchy (hy : Continuous y) (he : ∀ n z, y z n = -μ n * (c n * φ n z.val)) :
    UniformCauchySeqOn (partialGradient G c) atTop K := by
  have hh : TendstoUniformly (fun N (z : K) => partialSource μ φ c N z.val)
      (fun z => total (y z)) atTop := by
    simpa only [he,partialSource] using signed_uniform hy
  have hu := (tendstoUniformlyOn_univ.mpr hh).uniformCauchySeqOn
  obtain ⟨C,hC,hb⟩ := h.bound
  refine Metric.uniformCauchySeqOn_iff.mpr (fun ε hε => ?_)
  have hd : 0 < ε / 2 / C := by positivity
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hu _ hd
  refine ⟨N,fun m hm n hn z hz => (hb c m n _ hd ?_ z hz).trans_lt ?_⟩
  · exact fun r hr => hN m hm n hn ⟨r,hr⟩ (mem_univ _)
  rw [mul_div_cancel₀ _ hC.ne']
  exact half_lt_self hε

#print axioms cauchy

end Estimate
end Spatial

end NonLocalLib.Application.H4.Fifth
