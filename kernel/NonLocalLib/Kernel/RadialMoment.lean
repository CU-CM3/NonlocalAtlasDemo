module

public import NonLocalLib.Kernel.BondHistory
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Second moment of radial bond directions

Orthogonal changes of variables preserve the radial profile. Taking a trace
then determines the coefficient without differentiating that profile.
The condition at the origin is automatic for a weight containing |z|².
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialMoment

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel.BondHistory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {w : E → ℝ} {v u : E} {d : ℕ}

def Radial (w : E → ℝ) : Prop := ∀ x y, ‖x‖ = ‖y‖ → w x = w y

omit [FiniteDimensional ℝ E] in
theorem axis_meas : Measurable (axis (E:=E)) :=
  measurable_id.norm.inv.smul measurable_id

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem axis_bound (v z : E) : |⟪v,axis z⟫| ≤ ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (axis_unit _))

theorem angular_integrable (hi : Integrable w volume) (v : E) :
    Integrable (fun z => w z * ⟪v,axis z⟫ ^ 2) volume := by
  refine (hi.norm.mul_const (‖v‖ ^ 2)).mono'
    (hi.1.mul ((measurable_const.inner axis_meas).pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul,Real.norm_eq_abs (⟪v,axis z⟫ ^ 2),abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (axis_bound v z) 2

theorem rotate (hw : Radial w) (hu : ‖u‖ = ‖v‖) :
    (∫ z, w z * ⟪u,axis z⟫ ^ 2) = ∫ z, w z * ⟪v,axis z⟫ ^ 2 := by
  let R := (ℝ ∙ (u-v))ᗮ.reflection
  have hR : R u = v := Submodule.reflection_sub hu
  have he : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  rw [← R.measurePreserving.integral_comp he (fun z => w z * ⟪v,axis z⟫ ^ 2)]
  apply integral_congr_ae
  filter_upwards with z
  have haxis : axis (R z) = R (axis z) := by rw [axis,axis,R.norm_map,map_smul]
  rw [hw (R z) z (R.norm_map _),haxis,← hR,R.inner_map_map]

theorem trace (b : OrthonormalBasis (Fin d) ℝ E)
    (hw : Radial w) (hi : Integrable w volume) (h₀ : w 0 = 0)
    (hu : ‖u‖ = 1) :
    (d : ℝ) * (∫ z, w z * ⟪u,axis z⟫ ^ 2) = ∫ z, w z := by
  have hi' (i : Fin d) (_ : i ∈ Finset.univ) := angular_integrable hi (b i)
  have he (i : Fin d) : (∫ z, w z * ⟪b i,axis z⟫ ^ 2) =
      ∫ z, w z * ⟪u,axis z⟫ ^ 2 := rotate hw ((b.orthonormal.1 i).trans hu.symm)
  calc
    _ = ∑ i, ∫ z, w z * ⟪b i,axis z⟫ ^ 2 := by
      simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ = _ := by
      rw [← integral_finsetSum _ hi']
      apply integral_congr_ae
      filter_upwards with z
      rw [← Finset.mul_sum,b.sum_sq_inner_right]
      by_cases hz : z = 0
      · simp [hz,h₀]
      simp [axis_unit_of_ne hz]

theorem isotropic (b : OrthonormalBasis (Fin d) ℝ E)
    (hw : Radial w) (hi : Integrable w volume) (h₀ : w 0 = 0) (v : E) :
    (d : ℝ) * (∫ z, w z * ⟪v,axis z⟫ ^ 2) = (∫ z, w z) * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  have he (z : E) : w z * ⟪v,axis z⟫ ^ 2 =
      w z * ⟪axis v,axis z⟫ ^ 2 * ‖v‖ ^ 2 := by
    calc
      _ = w z * ⟪‖v‖ • axis v,axis z⟫ ^ 2 := by rw [axis_cancel]
      _ = _ := by rw [real_inner_smul_left]; ring
  simp_rw [he]
  rw [integral_mul_const,← mul_assoc,trace b hw hi h₀ (axis_unit_of_ne hv)]

#print axioms isotropic

end NonLocalLib.Kernel.RadialMoment
