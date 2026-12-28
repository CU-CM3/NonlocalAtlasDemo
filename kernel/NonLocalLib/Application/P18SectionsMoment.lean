module

public import NonLocalLib.Application.P18SectionsArea
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deriving the sign of the surface cost from the normalization of (2.23)

Lipton (2014), pp. 22–23, 28, 30. Nonnegativity alone would allow
the zero influence. The paper fixes a probability on each neighborhood
with total mass one. In the plane its normalizer is exactly the radial
factor multiplying the saturated value in (2.8).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {D : Set Plane} {T t r : ℝ} {x : Plane}

variable {u : ℝ → State} {f : State} {d v z w : Plane} {a b : ℝ}

def mass (J : ℝ → ℝ) := ∫ y in ball (0:Plane) 1, ‖y‖ * J ‖y‖

def weight (J : ℝ → ℝ) := ∫ r in Ioo (0:ℝ) 1, r^2 * J r

/-- Equation (2.23), centered at the origin at unit horizon. -/
def fraction (J : ℝ → ℝ) (S : Set Plane) :=
  1 / mass J * ∫ y in ball (0:Plane) 1, S.indicator (fun z => ‖z‖ * J ‖z‖) y

theorem radial (J : ℝ → ℝ) : mass J = 2 * π * weight J := by
  let w := fun r : ℝ => r * J r
  have h := integral_fun_norm_addHaar (volume : Measure Plane) ((Iio 1).indicator w)
  rw [show Module.finrank ℝ Plane = 2 by simp [Plane], nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, area 0 one_pos, one_pow, mul_one] at h
  have s : mass J = ∫ x : Plane, (Iio 1).indicator w ‖x‖ := by
    rw [mass, ← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with x
    simp [w,indicator]
  rw [s,h,weight]
  have he : (∫ r in Ioi (0:ℝ), r^(2-1:ℕ) • ((Iio 1).indicator w r)) =
      ∫ r in Ioo (0:ℝ) 1, r^2 * J r := by
    conv_rhs =>
      rw [← inter_eq_self_of_subset_right (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from Ioo_subset_Ioi_self),
        ← setIntegral_indicator measurableSet_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    by_cases hm : r < 1
    · simp [indicator,w,hm,show 0 < r from hr,sq,mul_assoc]
    simp [indicator,hm]
  rw [he]
  norm_num

theorem weight_pos {J : ℝ → ℝ} (hJ : ∀ r ∈ Icc 0 1, 0 ≤ J r)
    (hn : fraction J (ball (0:Plane) 1) = 1) : 0 < weight J := by
  have hw : 0 ≤ weight J := by
    apply setIntegral_nonneg measurableSet_Ioo
    intro r hr
    exact mul_nonneg (sq_nonneg _) (hJ r (Ioo_subset_Icc_self hr))
  apply hw.lt_of_ne
  intro he
  rw [fraction,radial,← he,mul_zero,div_zero,zero_mul] at hn
  exact zero_ne_one hn

theorem saturation_pos {F : ℝ → ℝ} {L : ℝ} (hf : ∀ r > 0, 0 < F r)
    (hc : ConcaveOn ℝ (Ici 0) F) (hl : Tendsto F atTop (𝓝 L)) : 0 < L := by
  apply (half_pos (hf 1 one_pos)).trans_le
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have h₂ : 0 < 2*r-1 := by linarith
  have h := hc.2 (show (1:ℝ) ∈ Ici 0 from zero_le_one)
    (show 2*r-1 ∈ Ici 0 from h₂.le) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show 1/2 * 1 + 1/2 * (2*r-1) = r by ring] at h
  linarith only [h,hf _ h₂]

end NonLocalLib.Application.P18.Sections
