module
public import NonLocalLib.Application.P18Origins
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Lower bound for arbitrary strong competitors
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

theorem visible_lower (whole : Bool) (hq : ‖q‖ = 1) (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hw : BoundedVersion u w M)
    (hv : Tendsto z atTop (𝓝 u)) :
    visibleCost whole q O U a b J w ≤ liminf
      (fun n => ENNReal.ofReal (physicalEnergy U (origins whole U) J f (δ n) (z n))) atTop := by
  have hK := (hJ 0 ⟨le_rfl,zero_le_one⟩).1.trans (hJ 0 ⟨le_rfl,zero_le_one⟩).2
  have hW := fun r (h : r ∈ Ico (0:ℝ) 1) => (hJ r ⟨h.1,h.2.le⟩).2
  have hp := fun r (h : r ∈ Ico (0:ℝ) 1) => (hJ r ⟨h.1,h.2.le⟩).1
  simp_rw [fun n => physical_exact H hj hJ hU hb (hd n)]
  have hm := fun n => zero_meas hU (z n)
  have hz : ∀ n, ∀ x ∉ U, zeroOutside (z n) x = 0 := fun n x hx => indicator_of_notMem hx _
  have hs := hw.strong hU hv
  cases whole
  · exact (transverse 2).window_lower (transverse_even 2) hq zero_le_one hK hj hW hp
      H.concave (law_continuous H) H.pos H.linear H.tail hU hb hd ht hw.1 hw.mem
      hM hw.2.2.1 hO hB hw.2.1 hm hs hz
  have hmo : MemLp w 2 (volume.restrict O) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
      ((zero_norm_le hU.measurableSet hw.2.1 O).trans_lt hw.mem.eLpNorm_lt_top)
  have ho := (transverse 2).core_lower hq zero_le_one hK hj hW hp H.concave (law_continuous H)
    H.pos H.linear H.tail hO hB hd ht hw.1 hmo hM hw.2.2.1 hm
    (zero_limit_on hU.measurableSet hw.2.1 hz hs O)
  refine ho.trans (liminf_le_liminf (.of_forall fun n => ?_))
  exact (transverse 2).paired_le_all hj H.toPotential.measurable (hm n) O (δ n) 1

#print axioms visible_lower

end NonLocalLib.Application.P18.ScalarSections
