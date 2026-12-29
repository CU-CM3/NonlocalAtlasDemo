module
public import NonLocalLib.Kernel.MoveSlope
public import NonLocalLib.Kernel.LineDensity
public import NonLocalLib.Kernel.LineJumps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identifying the density along almost every line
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

open NonLocalLib.Kernel.SliceLimit (EssentialDerivAt)

theorem Directional.gradient (h : Directional k D J N e w f g)
    (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) :
    ∀ᵐ z : Screen e ∂volume, ∀ᵐ t ∂volume.restrict (chord D e z),
      EssentialDerivAt (w ∘ point e z) (f (point e z t)) t := by
  filter_upwards [h.on_line hd he, (split_integrable he h.vol_int).prod_left_ae,
    h.oriented.lines_integrable hd he h.meas h.surf_int,
    h.oriented.covered.countable_lines hd he] with z hz hf hg hc
  exact local_slope (h.domain.preimage (isometry_point he z).continuous)
    (f:=f ∘ point e z) hf hg (singular_count hc) hz

theorem Directional.interior_gradient {u : E → ℝ}
    (h : Directional k D J N e (D.indicator u) f g)
    (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) :
    ∀ᵐ z : Screen e ∂volume, ∀ᵐ t ∂volume.restrict (chord D e z),
      EssentialDerivAt (u ∘ point e z) (f (point e z t)) t := by
  filter_upwards [h.gradient hd he] with z hz
  have ho := h.domain.preimage (isometry_point he z).continuous
  filter_upwards [hz,ae_restrict_mem ho.measurableSet] with t ht hu
  apply slope_local ht
  filter_upwards [ho.mem_nhds hu] with s hs
  exact indicator_of_mem (show point e z s ∈ D from hs) u

#print axioms Directional.gradient
#print axioms Directional.interior_gradient

end NonLocalLib.Kernel.Slicing
