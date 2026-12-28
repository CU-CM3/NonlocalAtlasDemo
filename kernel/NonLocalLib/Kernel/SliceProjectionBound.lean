module

public import NonLocalLib.Kernel.SliceProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Uniform essential bounds without prescribing a common exceptional set -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {e : ι → Body d} {r : ι → ℝ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w v₀ : Body d → V} {z : ℕ → Body d → V}

variable (P : Projection ι V)

theorem Projection.section_infty (he : Measurable e)
    (h : ∀ i, ‖e i‖ = 1) (hU : IsOpen U) (hw : Measurable w)
    (hb : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) :
    ∀ᵐ p ∂lineMeasure μ e, eLpNorm (P.sectionAt e w p) ∞
      (volume.restrict (windowSet U e p)) ≤ ENNReal.ofReal M := by
  let S := {p : ι × Body d | M < ‖P.read (p.1,w p.2)‖}
  have hs : MeasurableSet S := measurableSet_lt measurable_const
    (P.meas.comp (measurable_fst.prodMk (hw.comp measurable_snd))).norm
  let F := S.indicator (fun _ => (1 : ℝ≥0∞))
  have h₀ (i : ι) : ∀ᵐ x ∂volume.restrict U, F (i,x) = 0 := by
    filter_upwards [hb] with x hx
    exact Set.indicator_of_notMem (show (i,x) ∉ S from
      ((P.bound i (w x)).trans hx).not_gt) _
  filter_upwards [section_vanish he h hU (measurable_const.indicator hs) h₀] with p hp
  rw [eLpNorm_exponent_top (P.section_meas e hw p).aestronglyMeasurable,
    eLpNormEssSup_eq_essSup_eNorm]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hp] with t ht
  have ht' : ‖P.sectionAt e w p t‖ ≤ M := by
    by_contra! hn
    change F (p.1,point e p t) = 0 at ht
    unfold F at ht
    rw [Set.indicator_of_mem (show (p.1,point e p t) ∈ S from hn)] at ht
    exact one_ne_zero ht
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ht'

#print axioms Projection.section_infty
end NonLocalLib.Kernel.SliceLimit
