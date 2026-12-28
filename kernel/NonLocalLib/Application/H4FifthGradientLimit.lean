module

public import NonLocalLib.Application.H4FifthGradient
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A continuous boundary extension of the spatial derivative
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

/-- On the open interior the derivative is a Fréchet derivative.
Its values extend continuously to the compact closure. -/
def BoundaryC1 (K : Set E) (u : K → ℝ) :=
  Continuous u ∧ ∃ F : E → ℝ, ∃ g : E → (E →L[ℝ] ℝ),
    (∀ z : K, F z.val = u z) ∧ ContinuousOn g K ∧
    ∀ z ∈ interior K, HasFDerivAt F (g z) z

namespace Estimate

variable (h : Estimate K μ φ G)
include h

-- claim: H4-t3-1@1
/-- A finite elliptic estimate and continuity of the two coefficient
fields suffice to pass to the actual first derivative of the series.
The continuity holds up to the spatial boundary. -/
theorem limit (hx : Continuous x) (hy : Continuous y)
    (hv : ∀ n z, x z n = c n * φ n z.val)
    (he : ∀ n z, y z n = -μ n * (c n * φ n z.val)) :
    BoundaryC1 K (fun z => total (x z)) := by
  classical
  have hu := h.cauchy hy he
  have hlim : ∀ z : E, ∃ w : E →L[ℝ] ℝ, z ∈ K →
      Tendsto (fun N => partialGradient G c N z) atTop (𝓝 w) := by
    intro z
    by_cases hz : z ∈ K
    · obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (hu.cauchySeq hz)
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun hm => (hz hm).elim⟩
  choose g hg using hlim
  have ht := hu.tendstoUniformlyOn_of_tendsto hg
  let F := fun z => ∑' n, c n * φ n z
  have hi (z : K) : F z.val = total (x z) := by
    rw [← (total_series (x z)).tsum_eq]
    exact tsum_congr fun n => (hv n z).symm
  refine ⟨total.continuous.comp hx,F,g,hi,ht.continuousOn ?_,?_⟩
  · refine (Eventually.of_forall ?_).frequently
    intro N
    exact continuousOn_finsetSum _ (fun n _ => (show ContinuousOn (fun _ : E => c n) K from
      continuousOn_const).smul (h.continuous n))
  intro z hz
  refine hasFDerivAt_of_tendstoUniformlyOn (f:=fun N z => ∑ n ∈ Finset.range N, c n * φ n z)
    isOpen_interior (ht.mono interior_subset) ?_ ?_ hz
  · intro N r hr
    exact HasFDerivAt.fun_sum (fun n _ => (h.derivative n r hr).const_smul (c n))
  intro r hr
  let p : K := ⟨r,interior_subset hr⟩
  have hh : HasSum (fun n => c n * φ n r) (total (x p)) :=
    (total_series (x p)).congr_fun (fun n => (hv n p).symm)
  exact hh.summable.hasSum.tendsto_sum_nat

#print axioms limit

end Estimate
end Spatial

end NonLocalLib.Application.H4.Fifth
