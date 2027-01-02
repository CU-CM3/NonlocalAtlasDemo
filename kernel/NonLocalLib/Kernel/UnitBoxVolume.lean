module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A Cartesian marginal of Lebesgue volume on a Euclidean unit box
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.UnitBox

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {ι : Type} [Fintype ι]

def box (ι : Type) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  WithLp.ofLp ⁻¹' univ.pi fun _ : ι => Ioc (0:ℝ) 1

theorem coord {x : EuclideanSpace ℝ ι} (hx : x ∈ box ι) (i : ι) : x i ∈ Ioc (0:ℝ) 1 :=
  hx i (mem_univ _)

theorem measurable : MeasurableSet (box ι) :=
  (MeasurableSet.univ_pi (fun _ : ι => measurableSet_Ioc)).preimage
    (PiLp.volume_preserving_ofLp ι).measurable

theorem bounded : Bornology.IsBounded (box ι) := by
  have hk := (isCompact_univ_pi (s := fun _ : ι => Icc (0:ℝ) 1)
    fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : ι => ℝ))
  exact hk.isBounded.subset fun x hx =>
    ⟨WithLp.ofLp x, fun i _ => Ioc_subset_Icc_self (coord hx i), rfl⟩

theorem project (i : ι) :
    MeasurePreserving (fun x : EuclideanSpace ℝ ι => x i)
      (volume.restrict (box ι)) (volume.restrict (Ioc (0:ℝ) 1)) := by
  have hp := (PiLp.volume_preserving_ofLp ι).restrict_preimage
    (MeasurableSet.univ_pi (fun _ : ι => measurableSet_Ioc (a := (0:ℝ)) (b := 1)))
  rw [volume_pi, Measure.restrict_pi_pi] at hp
  let μ : ι → Measure ℝ := fun _ => volume.restrict (Ioc (0:ℝ) 1)
  have hμ : ∀ i : ι, IsProbabilityMeasure (μ i) :=
    fun _ => ⟨by simp [μ, Real.volume_Ioc]⟩
  exact (@measurePreserving_eval ι (fun _ => ℝ) _ _ μ hμ i).comp hp

theorem integrate (i : ι) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (∫ x in box ι, f (x i)) = ∫ z in (0:ℝ)..1, f z := by
  have hm := (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  rw [intervalIntegral.integral_of_le zero_le_one, ← (project i).map_eq, integral_map
    (project i).measurable.aemeasurable]
  rwa [(project i).map_eq]

end NonLocalLib.Kernel.UnitBox
