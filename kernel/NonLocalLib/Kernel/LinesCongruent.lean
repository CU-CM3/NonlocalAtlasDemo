module
public import NonLocalLib.Kernel.RecoveryOnSet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transferring both line limits to an almost-everywhere equal representative on the domain
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {L K σ δ η ε t s u : ℝ} {P : Set E} {z y : Screen e}

open NonLocalLib.Kernel.SliceLimit (leftSide rightSide)
theorem line_congr {v w : E → ℝ} (he : ‖e‖ = 1) (ho : IsOpen D)
    (hv : v =ᵐ[volume.restrict D] w) (h : ∀ᵐ z ∂volume, lineValues D v e z) :
    ∀ᵐ z ∂volume, lineValues D w e z := by
  have hg := (ae_restrict_iff' ho.measurableSet).mp hv
  have ha := (frame_volume he).quasiMeasurePreserving.ae hg
  have hb := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha)
  simp only [Prod.swap_prod_mk,frame_apply] at hb
  filter_upwards [h,hb] with z hz hq t ht
  obtain ⟨l,b,hl,hu⟩ := hz t ht
  have hh : ∀ᶠ s in 𝓝 t ⊓ ae (volume : Measure ℝ),
      (v ∘ point e z) s = (w ∘ point e z) s := by
    have hm : ∀ᶠ s in 𝓝 t, point e z s ∈ D :=
      (ho.preimage (isometry_point he z).continuous).mem_nhds ht
    filter_upwards [hm.filter_mono inf_le_left,hq.filter_mono inf_le_right] with s hs hs'
    exact hs' hs
  exact ⟨l,b,hl.congr' (hh.filter_mono (inf_le_inf nhdsWithin_le_nhds le_rfl)),
    hu.congr' (hh.filter_mono (inf_le_inf nhdsWithin_le_nhds le_rfl))⟩

#print axioms line_congr

end NonLocalLib.Kernel.Slicing
