module

public import NonLocalLib.Application.E6ContinueStrip
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import NonLocalLib.Kernel.TrajectoryWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · From finite to simultaneous observations

Finite interpolation at the nodes of any time partition suffices.
Compactness of a weak dual ball gives a single space-time velocity
meeting all observations without a pointwise choice of subsequences.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


theorem simultaneous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {I : Type*}
    (Y : I → H) (c : I → ℝ) (r : ℝ)
    (finite : ∀ s : Finset I, ∃ v : H, ‖v‖ ≤ r ∧ ∀ i ∈ s, ⟪v,Y i⟫ = c i) :
    ∃ v : H, ‖v‖ ≤ r ∧ ∀ i, ⟪v,Y i⟫ = c i := by
  classical
  let R := InnerProductSpace.toDual ℝ H
  let K : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r
  let B (s : Finset I) := K ∩ ⋂ i ∈ s, {w : WeakDual ℝ H | w (Y i) = c i}
  have hK : IsCompact K := WeakDual.isCompact_closedBall _ _
  have hB (s : Finset I) : IsCompact (B s) :=
    hK.inter_right (isClosed_biInter fun i _ => isClosed_eq
      (WeakDual.continuous_eval continuous_id (Y i)) continuous_const)
  have hd : Directed (· ⊇ ·) B := by
    have hm : Antitone B := by
      intro s t h w hw
      exact ⟨hw.1,mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hw.2 i (h hi)⟩
    exact fun s t => ⟨s ∪ t,hm (Finset.subset_union_left),hm (Finset.subset_union_right)⟩
  have hn (s : Finset I) : (B s).Nonempty := by
    obtain ⟨v,hv,hY⟩ := finite s
    refine ⟨StrongDual.toWeakDual (R v),?_,mem_iInter₂.mpr fun i hi => hY i hi⟩
    change R v ∈ Metric.closedBall 0 r
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (R.norm_map v).trans_le hv
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    B hd hn hB (fun s => (hB s).isClosed)
  have hk := (mem_iInter.mp hw ∅).1
  change w.toStrongDual ∈ Metric.closedBall 0 r at hk
  rw [Metric.mem_closedBall,dist_zero_right] at hk
  refine ⟨R.symm w.toStrongDual,(R.symm.norm_map _).trans_le hk,fun i => ?_⟩
  rw [show ⟪R.symm w.toStrongDual,Y i⟫ = w (Y i) from InnerProductSpace.toDual_symm_apply]
  exact mem_iInter₂.mp (mem_iInter.mp hw {i}).2 i (Finset.mem_singleton_self i)

#print axioms simultaneous

end NonLocalLib.Application.E6Continue
