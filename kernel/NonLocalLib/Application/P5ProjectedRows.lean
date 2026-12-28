module

public import NonLocalLib.Application.P5Norm
public import NonLocalLib.Kernel.AverageLimit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# P5 · Bounded projected averages at an interior scale

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Lemma 2.8, pp. 9–10. The truncated angular profile is bounded and no
continuity is imposed. For a displacement supported in the interior,
the diagonal row is integrated over the whole interaction ball.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω : Set (V d)}

open RadialMoment Metric
variable {U : Set (V d)} {R D : ℝ}

open BoundedAverage
variable {w : V d → ℝ} {B : ℝ}

def projector (w : V d → ℝ) (p : V d × V d) (v : V d) :=
  (w (p.1-p.2) * ⟪v,projection p⟫) • projection p

theorem projected_rows (hw : Measurable w)
    (hb : 0 ≤ B) (hB : ∀ z, |w z| ≤ B) :
    Rows (projector w) B := by
  refine ⟨hb,?_,?_,?_⟩
  · have hm : Measurable (fun p : (V d × V d) × V d => projection p.1) :=
      projection_measurable.measurable.comp measurable_fst
    exact ((hw.comp (measurable_fst.fst.sub measurable_fst.snd)).mul
      (measurable_snd.inner hm)).smul hm
  · intro p v
    rw [projector,norm_smul,Real.norm_eq_abs,abs_mul]
    apply le_trans (mul_le_of_le_one_right (by positivity) (axis_unit _))
    exact mul_le_mul (hB _) (axis_bound v _) (abs_nonneg _) hb
  intro p v u
  rw [projector,projector,real_inner_smul_right,real_inner_smul_right]
  ring

def diagonal (w : V d → ℝ) (u : Lp (V d) 2 (fieldMeasure Ω)) (p : V d × V d) : ℝ :=
  w (p.1-p.2) * ⟪u p.1,projection p⟫ ^ 2

theorem diagonal_integrable [IsFiniteMeasure (fieldMeasure Ω)]
    (hw : Measurable w) (hB : ∀ z, |w z| ≤ B) (u : Lp (V d) 2 (fieldMeasure Ω)) :
    Integrable (diagonal w u) ((fieldMeasure Ω).prod (fieldMeasure Ω)) := by
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  refine (hu.mul_prod (integrable_const B)).mono' ?_ ?_
  · exact ((hw.comp (measurable_fst.sub measurable_snd)).mul
      ((((Lp.stronglyMeasurable u).measurable.comp measurable_fst).inner
        projection_measurable.measurable).pow_const 2)).aestronglyMeasurable
  filter_upwards with p
  rw [diagonal,Real.norm_eq_abs,abs_mul,mul_comm]
  rw [abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (axis_bound (u p.1) (p.1-p.2)) 2)
    (hB _) (abs_nonneg _) (sq_nonneg _)

theorem Confined.diagonal_mass [IsFiniteMeasure (fieldMeasure Ω)]
    {u : Lp (V d) 2 (fieldMeasure Ω)} (hu : Confined U u) (hΩ : MeasurableSet Ω)
    (hd : ∀ x ∈ U, ∀ y, ‖y-x‖ < D → y ∈ Ω)
    (hw : Measurable w) (hB : ∀ z, |w z| ≤ B) (hr : Radial w)
    (hi : Integrable w volume) (h0 : w 0 = 0)
    (hs : ∀ z, D ≤ ‖z‖ → w z = 0) :
    (d:ℝ) * (∫ p, diagonal w u p ∂(fieldMeasure Ω).prod (fieldMeasure Ω)) =
      (∫ z, w z) * ‖u‖ ^ 2 := by
  rw [integral_prod _ (diagonal_integrable hw hB u),← integral_norm_sq,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  let g : V d → ℝ := fun z => w z * ⟪u x,axis z⟫ ^ 2
  have he : Ω.indicator (fun y => g (x-y)) = (fun y => g (x-y)) := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]
    rw [indicator_of_notMem hy]
    by_cases ho : x ∈ U
    · have hh := le_of_not_gt (fun h => hy (hd x ho y h))
      rw [norm_sub_rev] at hh
      simp [g,hs _ hh]
    simp [g,hx ho]
  change (d:ℝ) * (∫ y in Ω, g (x-y)) = _
  have hg : (fun y => g (x-y)) = (fun y => g (y-x)) := by
    funext y
    unfold g
    rw [hr _ _ (norm_sub_rev x y),← neg_sub y x]
    simp only [axis,norm_neg,smul_neg,inner_neg_right,neg_sq]
  rw [← integral_indicator hΩ,he,hg,integral_sub_right_eq_self]
  exact isotropic (EuclideanSpace.basisFun (Fin d) ℝ) hr hi h0 (u x)

#print axioms Confined.diagonal_mass

end NonLocalLib.Application.P5
