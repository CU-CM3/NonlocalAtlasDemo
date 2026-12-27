module

public import NonLocalLib.Application.N4MeshFormula
public import NonLocalLib.Application.N4MeshEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform fractional control by near translations and global L² error
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s p L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}


structure Control (μ : Measure E) (p A B h : ℝ) (u : E → ℝ) : Prop where
  meas : Measurable u
  square : MemLp u 2 μ
  small : (∫ x, u x^2 ∂μ) ≤ A*h^2
  near : ∀ z : E, ‖z‖ ≤ 1 → shift μ u z ≤ B*‖z‖^p

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem Control.dominated (hc : Control μ p A B h u) (hA : 0 ≤ A) (hh : h ∈ Icc (0:ℝ) 1)
    (s : ℝ) (z : E) :
    weighted s μ u z ≤ envelope s p A (4*A+|B|) h z := by
  have hfar := (shift_bound hc.square z).trans (mul_le_mul_of_nonneg_left hc.small
    (by norm_num : (0:ℝ) ≤ 4))
  unfold weighted envelope gain
  refine le_min (mul_le_mul_of_nonneg_left hfar (rad_nn _ _)) ?_
  rw [mul_left_comm (4*A+|B|)]
  apply mul_le_mul_of_nonneg_left _ (rad_nn _ _)
  rcases le_total ‖z‖ 1 with hz|hz
  · rw [min_eq_left hz]
    exact (hc.near z hz).trans (mul_le_mul_of_nonneg_right
      (by linarith only [le_abs_self B,hA]) (rpow_nonneg (norm_nonneg _) _))
  rw [min_eq_right hz,one_rpow,mul_one]
  exact hfar.trans (by
    have hh2 : h^2 ≤ 1 := by nlinarith only [hh.1,hh.2]
    linarith only [mul_le_mul_of_nonneg_left hh2 hA,abs_nonneg B])

theorem Control.result (hc : Control μ p A B h u) (hA : 0 ≤ A) (hh : h ∈ Icc (0:ℝ) 1)
    (hs : 0 < s) (hp : 2*s < p) :
    Sob μ s u ∧ size μ s u ≤ bound μ s p A (4*A+|B|) h := by
  have he : Integrable (envelope s p A (4*A+|B|) h) μ :=
    (majorant μ hs hp _).mono' (envelope_meas _ _ _ _ _ _).aestronglyMeasurable
      (Eventually.of_forall (envelope_bound hA (by positivity) s p h))
  have hm : Measurable (weighted s μ u) := by
    have h := shift_meas μ hc.meas
    unfold weighted radial
    fun_prop
  have hi : Integrable (weighted s μ u) μ := by
    apply he.mono' hm.aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ weighted s μ u z from
      mul_nonneg (rad_nn _ _) (shift_pos _ _ _))]
    exact hc.dominated hA hh s z
  obtain ⟨h1,h2⟩ := formula hc.meas hc.square s
  refine ⟨⟨hc.meas,hc.square,h1.mpr hi⟩,add_le_add hc.small ?_⟩
  rw [h2 hi]
  exact integral_mono hi he (hc.dominated hA hh s)

end NonLocalLib.Application.N4.Conforming
