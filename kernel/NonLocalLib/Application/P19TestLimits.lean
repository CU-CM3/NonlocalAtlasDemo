module
public import NonLocalLib.Application.P19TrueSlices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Directional derivatives on complete lines for a compact test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {k : ℕ} {D B J : Set E} {b : E → E}

variable {φ : E → ℝ}

def slopeAt (φ : E → ℝ) (e : E) (x : E) := fderiv ℝ φ x e

theorem test_integrable (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (e : E) :
    Integrable (slopeAt φ e) volume :=
  ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ e)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem test_on_line (he : ‖e‖ = 1) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (z : Screen e) :
    (∀ t, HasDerivAt (φ ∘ point e z) (slopeAt φ e (point e z t)) t) ∧
    Integrable (fun t => slopeAt φ e (point e z t)) volume ∧
    Tendsto (φ ∘ point e z) atBot (𝓝 0) ∧ Tendsto (φ ∘ point e z) atTop (𝓝 0) := by
  have hi := (isometry_point he z).isClosedEmbedding
  have hs := hc.comp_isClosedEmbedding hi
  obtain ⟨a,ha⟩ := hs.bddBelow
  obtain ⟨b,hb⟩ := hs.bddAbove
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    have hd : HasDerivAt (point e z) e t := by
      unfold point
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const e).const_add z.val)
    exact ((hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hd)
  · have h : Continuous (slopeAt φ e) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (h.comp hi.continuous).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ e).comp_isClosedEmbedding hi)
  · exact tendsto_const_nhds.congr' ((eventually_lt_atBot a).mono fun t ht =>
      Eq.symm (not_not.mp fun h => ht.not_ge (ha (subset_closure (show t ∈
        Function.support (φ ∘ point e z) from h)))))
  · exact tendsto_const_nhds.congr' ((eventually_gt_atTop b).mono fun t ht =>
      Eq.symm (not_not.mp fun h => ht.not_ge (hb (subset_closure (show t ∈
        Function.support (φ ∘ point e z) from h)))))

#print axioms test_integrable
#print axioms test_on_line

end NonLocalLib.Application.P19.IntegralGeometry
