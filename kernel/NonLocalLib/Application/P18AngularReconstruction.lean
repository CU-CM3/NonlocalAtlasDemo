module
public import NonLocalLib.Application.P18AngularIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Geometric meaning of the finite planar slice functional
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {U O A : Set (Body 2)} {w : Body 2 → ℝ} {q e : Body 2}
    {J f : ℝ → ℝ} {a b K C M B ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.BondPassage
variable {p : ℝ → ℝ}

theorem angular_reconstruction (hq : ‖q‖ = 1) (H : Law f p a b)
    (hj : Measurable J) (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K) (hr : 0 < radialMass 2 J)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hw : Measurable w)
    (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M) (hf : sectionCost q U a b J w < ∞) :
    ∃ s : Variation U (genuineJump U w) w, Faithful s ∧
      sectionCost q U a b J w = angularCost s a b J ∧
      gradientMass U s.grad < ∞ ∧ surface 1 (Body 2) (genuineJump U w) < ∞ := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hu : MemLp w 2 (volume.restrict U) :=
    MemLp.of_bound hw.aestronglyMeasurable M (.of_forall hm)
  have hK := (hJ 0 ⟨le_rfl,zero_lt_one⟩).1.trans (hJ 0 ⟨le_rfl,zero_lt_one⟩).2
  obtain ⟨hs,hl⟩ := (transverse 2).finite_family hq zero_le_one hK hj (fun r h => (hJ r h).2)
    H.concave (law_continuous H) H.pos H.linear H.tail ho hb hw hu hM hm hf
  obtain ⟨s,h,hc⟩ := planar_budget hq hj hJ hr H.pos H.cap ho hb (hu.integrable (by norm_num))
    hM (.of_forall hm) hf hs hl
  exact ⟨s,h,s.cost_eq hq H hj hJ hb hw hM hm,
    (cost_finite_iff s H.pos H.cap hr).mp (hc.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf))⟩

#print axioms angular_reconstruction

end NonLocalLib.Application.P18.ScalarSections
