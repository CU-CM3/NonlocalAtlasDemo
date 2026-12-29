module
public import NonLocalLib.Kernel.TimeSection
public import NonLocalLib.Kernel.PairedLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability of every term in weak balance
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.TimeProbes
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {d : ℕ} {U : Set (Body d)} {T : ℝ}
variable {F G : ℝ × Body d → ℝ}
  {V W : ℝ → SliceField U ℝ}

theorem section_integrable (u : SliceField U ℝ)
    (hc : Continuous F) (hk : HasCompactSupport F) (t : ℝ) :
    IntegrableOn (fun x => u x * F (t,x)) U :=
  (Lp.memLp u).integrable_mul (section_mem hc hk U t)

theorem sections_integrable (hc : Continuous F) (hk : HasCompactSupport F)
    [IsFiniteMeasure (volume.restrict U)] (hV : ContinuousOn V (Icc 0 T)) :
    IntegrableOn (fun t => ∫ x in U, V t x * F (t,x)) (Icc 0 T) := by
  have h := slice_cont (curve_rep U hc hk) (hk.uniformContinuous_of_continuous hc)
  simp_rw [← section_inner _ hc hk]
  exact (hV.inner (𝕜 := ℝ) h.continuousOn).integrableOn_Icc

theorem bulk_integrable {G H : Body d → Body d}
    (hg : MemLp G 2 (volume.restrict U)) (hh : MemLp H 2 (volume.restrict U)) :
    IntegrableOn (fun x => ⟪G x,H x⟫) U := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hg.toLp G) (hh.toLp H)).congr ?_
  filter_upwards [hg.coeFn_toLp,hh.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem tested_integrable {B : ℝ} {g : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
    (hg : ∀ n, ContinuousOn (g n) (Icc 0 T))
    (hb : ∀ n, ∀ t ∈ Icc 0 T, |g n t| ≤ B)
    (hl : ∀ t ∈ Icc 0 T, Tendsto (fun n => g n t) atTop (𝓝 (w t))) :
    IntegrableOn w (Icc 0 T) := by
  have hm : AEStronglyMeasurable w (volume.restrict (Icc 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hg n).aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hl t ht
  refine Integrable.of_bound hm B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact le_of_tendsto (hl t ht).abs (.of_forall fun n => hb n t ht)

#print axioms section_integrable
#print axioms sections_integrable
#print axioms bulk_integrable
#print axioms tested_integrable

end NonLocalLib.Kernel.TimeProbes
