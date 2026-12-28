module

public import NonLocalLib.Kernel.SliceMotion
public import NonLocalLib.Kernel.BondCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A uniform overlap even for influence sets with no interior -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


def meetAt (A : Set (Body d)) (v : Body d) := A ∩ (fun x => x + v) ⁻¹' A

theorem overlap_positive (hA : IsCompact A) (hp : 0 < volume A) :
    ∃ r > (0:ℝ), ∀ v : Body d, ‖v‖ < r → volume.real A / 2 ≤ volume.real (meetAt A v) := by
  have hf := hA.measure_lt_top (μ := volume)
  have hv : 0 < volume.real A := ENNReal.toReal_pos hp.ne' hf.ne
  have hs : volume A < ENNReal.ofReal (3/2*volume.real A) := by
    rw [← ENNReal.toReal_lt_toReal hf.ne ENNReal.ofReal_lt_top.ne,
      ENNReal.toReal_ofReal (by positivity)]
    change volume.real A < _
    linarith
  obtain ⟨O,hO,ho,hlt⟩ := A.exists_isOpen_lt_of_lt _ hs
  have hot := hlt.trans ENNReal.ofReal_lt_top
  have ht : volume.real O < 3/2*volume.real A := by
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_toReal hot.ne ENNReal.ofReal_lt_top.ne).mpr hlt |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨r,hr,V,hV,hsub⟩ := hA.exists_thickening_image_subset (f := id) ho
    (fun _ _ => continuousAt_id) hO
  rw [image_id] at hsub
  refine ⟨r,hr,?_⟩
  intro v hv'
  let T := (fun x => x + v) ⁻¹' A
  have hT : MeasurableSet T := hA.measurableSet.preimage (measurable_id.add_const v)
  have he : volume T = volume A := measure_preimage_add_right volume v A
  have hb : A ∪ T ⊆ O := by
    refine union_subset hO fun x hx => hsub ?_
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x+v,(show A ⊆ V from subset_of_mem_nhdsSet hV) hx,?_⟩
    simpa [dist_eq_norm] using hv'
  have hu := measureReal_union_add_inter (s := A) hT hf.ne (he.trans_ne hf.ne)
  have hx : volume.real T = volume.real A := congrArg ENNReal.toReal he
  change _ ≤ volume.real (A ∩ T)
  linarith [measureReal_mono hb hot.ne]

#print axioms overlap_positive
end NonLocalLib.Kernel.FractureScale
