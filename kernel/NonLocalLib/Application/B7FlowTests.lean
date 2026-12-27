module

public import NonLocalLib.Application.B7FlowEvolution
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Scalar tests of a weak derivative on the full interval
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators


def Test (T : ℝ) (F g : ℝ → ℝ) :=
  AbsolutelyContinuousOnInterval F 0 T ∧ ∀ᵐ t ∂clock T, HasDerivAt F (g t) t

theorem scalar_test {T : ℝ} {F g : ℝ → ℝ} (ht : 0 < T) (hg : Integrable g (clock T)) :
    Test T F g ↔ ∀ t ∈ Icc 0 T, F t = F 0 + ∫ r in Ioc 0 t, g r := by
  constructor
  · rintro ⟨ha,hd⟩ t hh
    have hs : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le hh.1,uIcc_of_le ht.le]
      exact Icc_subset_Icc_right hh.2
    have he := (ha.mono hs).integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hh.1] at he
    have he' : (∫ r in Ioc 0 t, g r) = ∫ r in Ioc 0 t, deriv F r := by
      apply integral_congr_ae
      apply ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hh.2) le_rfl)
      filter_upwards [hd] with r hr using hr.deriv.symm
    rw [he',he,add_sub_cancel]
  intro he
  let G (t : ℝ) := F 0 + ∫ r in (0:ℝ)..t, g r
  have hi : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hg
  have he' : EqOn G F (uIcc 0 T) := by
    rw [uIcc_of_le ht.le]
    intro t hh
    unfold G
    rw [intervalIntegral.integral_of_le hh.1,← he t hh]
  have hc : AbsolutelyContinuousOnInterval (fun _ => F 0) 0 T :=
    (show ContDiff ℝ 1 (fun _ : ℝ => F 0) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  refine ⟨(hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr he',?_⟩
  unfold clock
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hi.ae_hasDerivAt_integral]
    with t h h'
  have hn : uIcc 0 T ∈ 𝓝 t := by
    rw [uIcc_of_le ht.le]
    exact Icc_mem_nhds h.1 h.2
  apply ((h' (mem_of_mem_nhds hn) 0 left_mem_uIcc).const_add (F 0)).congr_of_eventuallyEq
  filter_upwards [hn] with s hs using (he' hs).symm

end NonLocalLib.Application.B7.Flow
