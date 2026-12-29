module
public import NonLocalLib.Kernel.LineIdentity
public import NonLocalLib.Kernel.SpecialLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The forward slicing result with a summable variation bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}
open NonLocalLib.Kernel.SliceLimit (Test jumps)
open scoped ContDiff
variable {a b : ℝ} {D : Set E} {w f g : E → ℝ}

theorem Directional.special (h : Directional k D J N e (D.indicator w) (D.indicator f) g)
    (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) :
    ∀ᵐ z : Screen e ∂volume, SpecialLine (chord D e z) (chord J e z)
      (w ∘ point e z) (D.indicator f ∘ point e z) (g ∘ point e z) := by
  filter_upwards [h.on_line hd he, (split_integrable he h.fun_int).prod_left_ae,
    (split_integrable he h.vol_int).prod_left_ae, h.oriented.covered.countable_lines hd he,
    h.oriented.lines_integrable hd he h.meas h.surf_int] with z hz hw hf hc hg
  have ho : IsOpen (chord D e z) := h.domain.preimage (isometry_point he z).continuous
  refine ⟨ho,?_,hc,fun _ ht => h.inside ht,hf,fun x hx => indicator_of_notMem (show point e z x ∉ D from hx) f,hg,?_⟩
  · exact hw.integrableOn.congr_fun (fun x hx =>
      indicator_of_mem (show point e z x ∈ D from hx) w) ho.measurableSet
  intro x hx
  obtain ⟨a,b,hx',c,hq⟩ := hz x hx
  refine ⟨c,?_⟩
  have hi : ∀ᶠ t in 𝓝 x ⊓ ae (volume : Measure ℝ), t ∈ chord D e z :=
    Eventually.filter_mono inf_le_left (ho.mem_nhds hx)
  filter_upwards [NonLocalLib.Kernel.SliceLimit.local_ae le_rfl hx' hq,hi] with t ht hu
  simpa only [fiber,Function.comp_apply,indicator_of_mem (show point e z t ∈ D from hu)] using ht

theorem Directional.variation (h : Directional k D J N e w f g)
    (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) :
    Integrable (fun z => lineVariation (chord J e z) (f ∘ point e z) (g ∘ point e z)) volume := by
  have hv := ((split_integrable he h.vol_int.norm).swap).integral_prod_left
  have hs := (h.oriented.signed hd he h.meas.norm h.surf_int.norm).1
  exact hv.add hs

#print axioms Directional.special
#print axioms Directional.variation

end NonLocalLib.Kernel.Slicing
