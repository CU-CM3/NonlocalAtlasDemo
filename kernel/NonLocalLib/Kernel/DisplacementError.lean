module
public import NonLocalLib.Kernel.SliceField
public import NonLocalLib.Kernel.RadiusWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Displacement error for zero extensions on finite bodies
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}
variable {V : Type*} [NormedAddCommGroup V]
variable [IsFiniteMeasure (volume.restrict U)]

theorem zero_integrable (hU : IsOpen U) (u : SliceField U V) :
    Integrable (zeroOutside u) :=
  (integrable_indicator_iff hU.measurableSet).mpr ((Lp.memLp u).integrable (by norm_num))

theorem finite_l1 {u : ℕ → SliceField U V} {v : SliceField U V}
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => ∫ y in U, ‖u n y-v y‖) atTop (𝓝 0) := by
  let ν := volume.restrict U
  let F := fun n => ⇑(u n) - ⇑v
  have hm (n : ℕ) : MemLp (F n) 2 ν := (Lp.memLp (u n)).sub (Lp.memLp v)
  let k := 1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal
  have hk : ν univ ^ k ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num [k]) (measure_ne_top _ _)
  have ht := ENNReal.Tendsto.mul_const ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp h)
    (Or.inr hk)
  rw [zero_mul] at ht
  have hs : Tendsto (fun n => eLpNorm (F n) 1 ν) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
      (fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
        (hm n).aestronglyMeasurable)
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
  rw [ENNReal.toReal_zero] at hr
  refine hr.congr' (.of_forall fun n => ?_)
  have hi := (hm n).integrable (by norm_num)
  exact (Lp.norm_toLp (F n) (memLp_one_iff_integrable.mpr hi)).symm.trans
    (L1.norm_of_fun_eq_integral_norm hi)

theorem zero_l1 (hU : IsOpen U) {u : ℕ → SliceField U V} {v : SliceField U V}
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => ∫ y, ‖zeroOutside (u n) y-zeroOutside v y‖) atTop (𝓝 0) := by
  refine (finite_l1 h).congr' (.of_forall fun n => ?_)
  simp only [zeroOutside]
  have he := U.indicator_sub (⇑(u n)) (⇑v)
  simp_rw [← congrFun he, norm_indicator_eq_indicator_norm]
  exact (integral_indicator hU.measurableSet).symm

#print axioms zero_integrable
#print axioms finite_l1
#print axioms zero_l1

end NonLocalLib.Kernel.BondPassage
