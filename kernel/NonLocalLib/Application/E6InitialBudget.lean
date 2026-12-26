module

public import NonLocalLib.Application.E6InitialStorage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A uniform energy budget inherited from implicit steps
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Initial

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a h k t s b B : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}
    {u v : bounded μ}

theorem drop (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hT : BoundedFlow κ m J T)
    (f : bounded μ) {r : ℝ≥0} (hr : 0 < r) {G : Energy κ}
    (hG : Power κ m (T.run r f).val G) :
    (r:ℝ) * ‖G‖^2 ≤ storage μ m f.val - storage μ m (T.run r f).val := by
  obtain ⟨B,hB,hb⟩ := E6StepMoment.bound f
  have hi := potential_limit hm
    (fun n => E6EulerConvergence.cap hm hT.equation (E6EulerGrid.width_pos hr n) f hB.le hb (n+1))
    (later_cap hm hT f hB.le hb r) (hT.limit f r hr)
  choose P hp hk using fun n => grid_discharge hκ hm hT.equation (E6EulerGrid.width_pos hr n) f n
  have h := ((tendsto_const_nhds (x := storage μ m f.val)).sub hi).div_const (r:ℝ)
  have hd (n : ℕ) : ‖P n‖^2 ≤
      (storage μ m f.val - storage μ m ((J (width r n))^[n+1] f).val)/(r:ℝ) := by
    have he := hk n
    rw [E6EulerGrid.exact_time] at he
    rw [le_div_iff₀ (NNReal.coe_pos.mpr hr),mul_comm]
    exact le_sub_iff_add_le.mpr he
  obtain ⟨Z,hZ,hz⟩ := power_limit hκ hm (hT.limit f r hr) hp hd h
  rw [unique_jump hZ hG,le_div_iff₀ (NNReal.coe_pos.mpr hr),mul_comm] at hz
  exact hz

theorem continuous_storage (hm : 0 < m) (hT : BoundedFlow κ m J T)
    (f : bounded μ) :
    Continuous (fun s : ℝ => storage μ m (T.run s.toNNReal f).val) := by
  obtain ⟨B,hB,hb⟩ := E6StepMoment.bound f
  exact continuous_iff_continuousAt.mpr fun _ => potential_limit hm
    (fun _ => later_cap hm hT f hB.le hb _) (later_cap hm hT f hB.le hb _)
    (((hT.time f).comp continuous_real_toNNReal).tendsto _)

#print axioms drop
#print axioms continuous_storage

end Initial

end NonLocalLib.Application.E6Continue
