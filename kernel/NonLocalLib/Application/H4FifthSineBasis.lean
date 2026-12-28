module

public import NonLocalLib.Application.H4FifthSineDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The complete normalized Dirichlet basis on every bounded interval starting at zero
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
namespace Sine
variable {M : ℝ} {ν : Measure (Icc 0 M)} [IsFiniteMeasure ν]

theorem trivial_orthogonal (hM : 0 < M) (hν : ν = domain hM) :
    (Submodule.span ℝ (range (family ν)))ᗮ = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro g hg
  have hh : ∀ n, ⟪g,family ν n⟫ = 0 := fun n =>
    (Submodule.mem_orthogonal' _ g).mp hg _ (Submodule.subset_span ⟨n,rfl⟩)
  obtain ⟨v,hv⟩ := weighted g
  have h₀ : v = 0 := l2_zero (fun f => (multiply_inner hv f).trans (test_packet hh hM f))
  have hi : ∀ᵐ z : Icc 0 M ∂ν, z.val ∈ Ioo 0 M := by
    rw [hν]
    exact domain_ae hM
  rw [h₀] at hv
  apply Lp.ext
  filter_upwards [hv,hi,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=ν)] with z hz hi' he
  rw [he] at hz ⊢
  exact (mul_eq_zero.mp hz.symm).resolve_right (ground hM hi').ne'

-- claim: H4-t3-1@1
/-- Remark 3.5 on (0,M). Dirichlet eigenfunctions with the L²
normalization form a complete Hilbert basis. Completeness follows
from cosine shifts and Stone–Weierstrass. -/
theorem complete_basis (hM : 0 < M) (hν : ν = domain hM) :
    ∃ B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν), Represents B (mode M) := by
  let h := orthonormal hM hν
  let hc := trivial_orthogonal hM hν
  let B := HilbertBasis.mkOfOrthogonalEqBot h hc
  have hB : ⇑B = family ν := HilbertBasis.coe_mkOfOrthogonalEqBot h hc
  refine ⟨B,fun n => ?_⟩
  rw [hB]
  rfl

#print axioms complete_basis

end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
