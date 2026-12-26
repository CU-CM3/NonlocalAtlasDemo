module

public import NonLocalLib.Application.E6InitialBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Integrating the drop on a positive time interval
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

theorem backward_drop (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hT : BoundedFlow κ m J T)
    (f : bounded μ) {G : Energy κ} (hG : Power κ m (T.run t.toNNReal f).val G)
    (hh : 0 < h) (ht : h ≤ t) :
    h * ‖G‖^2 ≤ storage μ m (T.run (t-h).toNNReal f).val -
      storage μ m (T.run t.toNNReal f).val := by
  let u := T.run (t-h).toNNReal f
  have he : (T.run h.toNNReal u).val = (T.run t.toNNReal f).val := by
    unfold u
    rw [← T.agree,← T.agree,← T.agree,← T.add]
    congr 2
    apply NNReal.eq
    rw [NNReal.coe_add,Real.coe_toNNReal _ hh.le,Real.coe_toNNReal _ (sub_nonneg.mpr ht),
      Real.coe_toNNReal _ (hh.le.trans ht),add_sub_cancel]
  have h' := drop hκ hm hT u (Real.toNNReal_pos.mpr hh) (G := G) (by rw [he];exact hG)
  rw [he,Real.coe_toNNReal _ hh.le] at h'
  exact h'

theorem slab (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hT : BoundedFlow κ m J T)
    (f : bounded μ) {G : ℝ → Energy κ} (ha : 0 < a) (hab : a ≤ b)
    (hG : ∀ t > 0, Power κ m (T.run t.toNNReal f).val (G t))
    (hi : MemLp G 2 (volume.restrict (Ioc a b))) :
    (∫ t in Ioc a b, ‖G t‖^2) ≤ storage μ m (T.run a.toNNReal f).val -
      storage μ m (T.run b.toNNReal f).val := by
  let F := fun t : ℝ => -storage μ m (T.run t.toNNReal f).val
  have hF : Continuous F := (continuous_storage hm hT f).neg
  rw [show storage μ m (T.run a.toNNReal f).val - storage μ m (T.run b.toNNReal f).val =
    F b - F a by unfold F; rw [neg_sub_neg]]
  apply ge_of_tendsto (Entropy.integrated_limit hF hab)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with h hh h'
  have hh' : 0 < h := hh
  have hj : IntegrableOn (fun t => F t-F (t-h)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((hF.sub (hF.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _)
  rw [le_inv_mul_iff₀ hh',← integral_const_mul]
  refine integral_mono_ae (((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi).const_mul _) hj ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  unfold F
  rw [neg_sub_neg]
  exact backward_drop hκ hm hT f (hG t (ha.trans ht.1)) hh' (le_trans (le_of_lt h') ht.1.le)

#print axioms slab

end Initial

end NonLocalLib.Application.E6Continue
