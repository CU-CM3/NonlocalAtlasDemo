module

public import NonLocalLib.Application.N4MeshContraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossing a cell boundary costs a layer of relative thickness at most n times the translation divided by the inradius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure]


theorem layer_measure (μ : Measure E) [μ.IsAddHaarMeasure]
    (hc : Convex ℝ K) (hk : MeasurableSet K) (hfin : μ K ≠ ⊤)
    (hr : 0 < r) (hin : closedBall a r ⊆ K) (z : E) :
    r * μ.real (layer K z) ≤ (finrank ℝ E:ℝ) * ‖z‖ * μ.real K := by
  by_cases hz : ‖z‖ ≤ r
  · let J := K ∩ (fun x => z+x) ⁻¹' K
    have hJ : J ⊆ K := inter_subset_left
    have hm : MeasurableSet J := hk.inter
      (hk.preimage (measurable_const.add measurable_id))
    have hL : layer K z = K \ J := by ext;simp [layer,J]
    have hs := measureReal_mono (μ := μ) (contract hc hr hin hz) (measure_ne_top_of_subset hJ hfin)
    have ha := sub_nonneg.mpr ((div_le_one hr).mpr hz)
    change (μ _).toReal ≤ μ.real J at hs
    rw [μ.addHaar_image_homothety,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _),abs_of_nonneg (pow_nonneg ha _)] at hs
    have hb := one_add_mul_le_pow (show -2 ≤ -(‖z‖/r) by linarith) (finrank ℝ E)
    rw [← sub_eq_add_neg] at hb
    have h : μ.real (layer K z) ≤ (finrank ℝ E:ℝ) * (‖z‖/r) * μ.real K := by
      rw [hL,measureReal_sdiff hJ hm hfin]
      change _ * μ.real K ≤ _ at hs
      linarith only [hs,mul_le_mul_of_nonneg_right hb (measureReal_nonneg (μ := μ) (s := K))]
    refine (mul_le_mul_of_nonneg_left h hr.le).trans_eq ?_
    field_simp
  have hn : (1:ℝ) ≤ finrank ℝ E := by exact_mod_cast
    (show 1 ≤ finrank ℝ E from Module.finrank_pos)
  have hd : r ≤ (finrank ℝ E:ℝ)*‖z‖ :=
    (not_le.mp hz).le.trans (le_mul_of_one_le_left (norm_nonneg _) hn)
  exact mul_le_mul hd (measureReal_mono sdiff_subset hfin) measureReal_nonneg (by positivity)

end NonLocalLib.Application.N4.Conforming
