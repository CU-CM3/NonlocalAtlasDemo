module
public import NonLocalLib.Kernel.SpecialSections
public import NonLocalLib.Kernel.SegmentVariation
public import NonLocalLib.Kernel.SliceUpperMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact increments from a weak derivative with no jump measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PhaseField
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {w g v r f : ℝ → ℝ} {x h ε a b : ℝ}

/-- A single full-measure set of endpoints works for every interval. -/
theorem line_endpoints (hw : SpecialLine univ ∅ w g (fun _ => 0)) :
    ∃ S : Set ℝ, (∀ᵐ t : ℝ ∂volume, t ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≤ y → w y - w x = ∫ t in Ioc x y, g t := by
  obtain ⟨c,hc,he⟩ := local_constants (r := fun t => w t - cumulative volume g t)
    hw.domain (by
      intro t ht
      obtain ⟨l,hl⟩ := hw.primitive t ht
      exact ⟨l,hl.mono fun y hy => by
        simp [cumulative] at hy ⊢
        linarith⟩)
  have hq (x : ℝ) : c 0 = c x :=
    isPreconnected_univ.induction₂ (fun i j => c i = c j)
      (fun i hi => ((hc i hi).filter_mono nhdsWithin_le_nhds).mono fun _ h' => h'.symm)
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) (mem_univ 0) (mem_univ x)
  refine ⟨{x | w x - cumulative volume g x = c 0},local_full_global ?_,?_⟩
  · intro x
    filter_upwards [he x (mem_univ x)] with y hy
    exact hy.trans (hq x).symm
  intro x hx y hy hxy
  change w x - cumulative volume g x = c 0 at hx
  change w y - cumulative volume g y = c 0 at hy
  have hi (z : ℝ) : cumulative volume g z = ∫ t in Iic z, g t := by
    rw [cumulative,integral_Iic_eq_integral_Iio]
  have hh : Iic x ∪ Ioc x y = Iic y := Iic_union_Ioc_eq_Iic hxy
  have hu := setIntegral_union (show Disjoint (Iic x) (Ioc x y) from
    disjoint_left.mpr fun _ h h' => h'.1.not_ge h)
    measurableSet_Ioc (hw.volume.integrableOn) (hw.volume.integrableOn)
  rw [hh,← hi,← hi] at hu
  linarith

#print axioms line_endpoints

end NonLocalLib.Kernel.PhaseField
