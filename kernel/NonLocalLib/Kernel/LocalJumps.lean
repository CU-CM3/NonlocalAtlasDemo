module
public import NonLocalLib.Kernel.LineProbes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jump sets are intrinsic to the open region
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

theorem local_jumps {U : Set ℝ} (ho : IsOpen U) (hu : EqOn w f U) :
    jumps U w = jumps U f := by
  ext x
  by_cases hx : x ∈ U
  · have ha : w =ᶠ[𝓝 x] f :=
      (eventually_mem_set.mpr (ho.mem_nhds hx)).mono fun _ h => hu h
    have hl : w =ᶠ[leftSide x] f := ha.filter_mono (inf_le_left.trans nhdsWithin_le_nhds)
    have hr : w =ᶠ[rightSide x] f := ha.filter_mono (inf_le_left.trans nhdsWithin_le_nhds)
    exact ⟨by
      rintro ⟨h,l,r,pl,pr,hn⟩
      exact ⟨h,l,r,pl.congr' hl,pr.congr' hr,hn⟩,by
      rintro ⟨h,l,r,pl,pr,hn⟩
      exact ⟨h,l,r,pl.congr' hl.symm,pr.congr' hr.symm,hn⟩⟩
  exact iff_of_false (fun h => hx h.1) (fun h => hx h.1)

#print axioms local_jumps

end NonLocalLib.Kernel.Slicing
