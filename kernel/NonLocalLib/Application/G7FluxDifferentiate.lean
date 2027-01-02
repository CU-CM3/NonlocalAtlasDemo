module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G7FluxRadial
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Differentiating continuous families on the bounded support
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Flux

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.PowerFlux
open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7ConsistencyEvent NonLocalLib.Application.G7Radial

variable {d : ℕ} {Φ : ℝ → ℝ} {B : ℝ}

theorem under_integral {F G : ℝ → Vec d → ℝ} (R : Radial Φ B)
    (hf : ∀ t, Continuous (F t)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ z t, HasDerivAt (fun s => F s z) (G t z) t) :
    Integrable (G 0) (κ d Φ) ∧ HasDerivAt (fun t => ∫ z, F t z ∂κ d Φ)
      (∫ z, G 0 z ∂κ d Φ) 0 := by
  let _ := finite R d
  let S := Icc (-1:ℝ) 1
  have hs : S ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨M,hM⟩ := ((show IsCompact S from isCompact_Icc).prod (isCompact_closedBall (0:Vec d) 2)).exists_bound_of_continuousOn hg.continuousOn
  have hg0 : Continuous (G 0) := hg.comp (continuous_const.prodMk continuous_id)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) hs
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable) (integrable R (hf 0))
    hg0.aestronglyMeasurable ?_ (integrable_const M) (ae_of_all _ fun z t _ => hd z t)
  filter_upwards [support Φ d] with z hz
  intro t ht
  exact hM (t,z) ⟨ht,ball_subset_closedBall hz⟩

end NonLocalLib.Application.G7.Flux
