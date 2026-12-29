module
public import NonLocalLib.Kernel.VolumeSquares
public import NonLocalLib.Kernel.EssentialLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic cost of a section density vanishes off the body
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} {U O : Set E} {u g : E → ℝ}

theorem local_square (he : ‖e‖ = 1) (hU : IsOpen U) (hO : IsOpen O) (hi : U ⊆ O)
    (hz : ∀ x ∉ U, u x = 0) (hg : IntegrableOn g O)
    (hd : ∀ᵐ z : Screen e ∂volume, ∀ᵐ t ∂volume.restrict (chord O e z),
       EssentialDerivAt (u ∘ point e z) (g (point e z t)) t) :
    bulkMass O g = bulkMass U g := by
  rw [← bulk_split he hO hg, ← bulk_split he hU (hg.mono_set hi)]
  refine lintegral_congr_ae ?_
  filter_upwards [hd] with z h
  let F := fun t => ENNReal.ofReal (g (point e z t) ^ 2)
  have hu : MeasurableSet (chord U e z) :=
    (hU.preimage (isometry_point he z).continuous).measurableSet
  have ho : MeasurableSet (chord O e z) :=
    (hO.preimage (isometry_point he z).continuous).measurableSet
  have hs : chord U e z ⊆ chord O e z := fun _ ht => hi ht
  have hem : (∫⁻ t in chord O e z \ chord U e z, F t) = 0 := by
    have h₁ := h.filter_mono (ae_mono (Measure.restrict_mono_set volume
      (show chord O e z \ chord U e z ⊆ chord O e z from sdiff_subset)))
    have h₂ := ae_level (u := u ∘ point e z) (c := 0)
      (S := chord O e z \ chord U e z) (ho.inter hu.compl) (fun t ht => hz _ ht.2)
    rw [← lintegral_zero (μ := volume.restrict (chord O e z \ chord U e z))]
    refine lintegral_congr_ae ?_
    filter_upwards [h₁,h₂] with t ht ht'
    simp [F,ht' _ ht]
  have h₃ := lintegral_inter_add_sdiff (μ := volume) F (chord O e z) hu
  rw [inter_eq_self_of_subset_right hs, hem,add_zero] at h₃
  exact h₃.symm

#print axioms local_square

end NonLocalLib.Kernel.Slicing
