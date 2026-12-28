module

public import NonLocalLib.Kernel.CrackOverlap
public import NonLocalLib.Kernel.CrackExterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The average over a positive-measure family controls every short translation -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


theorem meet_shift {g : Body d → ℝ} (hm : MeasurableSet A)
    (hi : IntegrableOn g A) (hp : ∀ x, 0 ≤ g x) (v : Body d) :
    (∫ x in meetAt A v, g (x+v)) ≤ ∫ x in A, g x := by
  let T := (fun x => x+v) ⁻¹' A
  have hT : MeasurableSet T := hm.preimage (measurable_id.add_const v)
  have he : T.indicator (fun x => g (x+v)) = fun x => A.indicator g (x+v) := by
    ext x
    by_cases hx : x+v ∈ A
    · rw [Set.indicator_of_mem (show x ∈ T from hx), Set.indicator_of_mem hx]
    rw [Set.indicator_of_notMem (show x ∉ T from hx), Set.indicator_of_notMem hx]
  have h : IntegrableOn (fun x => g (x+v)) T := by
    rw [← integrable_indicator_iff hT,he]
    exact (hi.integrable_indicator hm).comp_add_right _
  refine (setIntegral_mono_set h (.of_forall fun _ => hp _)
    (.of_forall (show meetAt A v ⊆ T from inter_subset_right))).trans_eq ?_
  rw [← integral_indicator hT,he,integral_add_right_eq_self,integral_indicator hm]

theorem mean_short (hw : Field U w M) (hA : IsCompact A) (v : Body d) :
    volume.real (meetAt A v) * variation w (ε • v) ≤
      2 * ∫ ξ in A, variation w (ε • ξ) := by
  let g := fun ξ => variation w (ε • ξ)
  have hg : Measurable (fun ξ : Body d => ε • ξ) := by fun_prop
  have hi : IntegrableOn g A := hw.var_int hA.measure_lt_top.ne hg
  have hs : meetAt A v ⊆ A := inter_subset_left
  have hf : volume (meetAt A v) ≠ ∞ := (measure_mono hs).trans_lt hA.measure_lt_top |>.ne
  have hc := integrableOn_const (C := variation w (ε • v)) hf
  have ht : IntegrableOn (fun x => g (x+v)) (meetAt A v) :=
    hw.var_int hf (hg.comp (measurable_id.add_const v))
  have hx (x : Body d) : variation w (ε • v) ≤ g (x+v) + g x := by
    have h := hw.variation_add (ε • (x+v)) (-(ε • x))
    rw [variation_neg,smul_add,add_right_comm,add_neg_cancel,zero_add] at h
    simpa only [g,smul_add] using h
  have hh := integral_mono hc (ht.add (hi.mono_set hs)) hx
  rw [setIntegral_const,smul_eq_mul] at hh
  refine hh.trans ((integral_add ht (hi.mono_set hs)).trans_le ?_)
  rw [two_mul]
  exact add_le_add (meet_shift hA.measurableSet hi (fun _ => variation_nonneg _ _) v)
    (setIntegral_mono_set hi (.of_forall fun _ => variation_nonneg _ _) (.of_forall hs))

#print axioms meet_shift
#print axioms mean_short
end NonLocalLib.Kernel.FractureScale
