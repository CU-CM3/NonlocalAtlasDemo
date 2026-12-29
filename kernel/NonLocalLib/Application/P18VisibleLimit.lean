module
public import NonLocalLib.Application.P18Origins
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Constant recovery in the actual planar energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}
variable {O : Set (Body 2)} {w : Body 2 → ℝ} {whole : Bool}

theorem visible_limit (whole : Bool) (hq : ‖q‖ = 1) (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hw : BoundedVersion u w M)
    (hv : Convex ℝ U) :
    Tendsto (fun n => ENNReal.ofReal (physicalEnergy U (origins whole U) J f (δ n) u))
      atTop (𝓝 (visibleCost whole q O U a b J w)) := by
  have hK := (hJ 0 ⟨le_rfl,zero_le_one⟩).1.trans (hJ 0 ⟨le_rfl,zero_le_one⟩).2
  have hW := fun r (h : r ∈ Ico (0:ℝ) 1) => (hJ r ⟨h.1,h.2.le⟩).2
  have hp := fun r (h : r ∈ Ico (0:ℝ) 1) => (hJ r ⟨h.1,h.2.le⟩).1
  have hf := (extended H.concave (law_continuous H) H.pos H.linear H.tail).measurable
  suffices h : Tendsto (fun n => (transverse 2).potential (origins whole U) 1 J f (δ n) w)
      atTop (𝓝 (visibleCost whole q O U a b J w)) by
    refine h.congr' (.of_forall fun n => ?_)
    dsimp only
    rw [physical_exact H hj hJ hU hb (hd n)]
    exact hw.cost (transverse 2) hU hj hf (hd n) 1 _
  cases whole
  · exact (transverse 2).window_limit (transverse_even 2) hq zero_le_one hK hj hW hp
      H.concave (law_continuous H) H.pos H.linear H.tail hU hb hd ht hw.1 hw.mem
      hM hw.2.2.1 hO hB hi hw.2.1 hv
  exact (transverse 2).whole_limit hq zero_le_one hK hj hW H.concave (law_continuous H)
    H.pos H.linear H.tail hU hb hd ht hw.1 hw.mem hM hw.2.2.1 hO hB hi hw.2.1

#print axioms visible_limit

end NonLocalLib.Application.P18.ScalarSections
