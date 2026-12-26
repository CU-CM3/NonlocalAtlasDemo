module

public import NonLocalLib.Application.H9ContinueErrorWaveImpulse
public import NonLocalLib.Kernel.SectorIntegral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · From the actual contour to paired ray and arc integrals

Both rays start at 1/t. The discrete ray stops at R, whereas the
continuous ray extends to infinity. Their difference retains the
outer tail with its correct orientation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

def radial (t φ : ℝ) (F : ℂ → E) (r : ℝ) :=
  direction φ • (exp ((t:ℂ)*point r φ) • F (point r φ))

def paired (t θ : ℝ) (F : ℂ → E) (r : ℝ) := radial t θ F r - radial t (-θ) F r

def circular (t δ : ℝ) (F : ℂ → E) (φ : ℝ) :=
  (point δ φ * I) • (exp ((t:ℂ)*point δ φ) • F (point δ φ))

def differencePart (t R θ : ℝ) (F G : ℂ → E) : SectorPart E where
  ray := fun r => (Ioc t⁻¹ R).indicator (paired t θ F) r -
    (Ioi t⁻¹).indicator (paired t θ G) r
  arc := fun φ => circular t t⁻¹ F φ - circular t t⁻¹ G φ

def onPaths (F : ℂ → E) (δ R θ : ℝ) : Prop :=
  (∀ φ : ℝ, φ = θ ∨ φ = -θ → ContinuousOn (fun r => F (point r φ)) (Icc δ R)) ∧
  ContinuousOn (fun φ => F (point δ φ)) (Icc (-θ) θ)

def onWhole (F : ℂ → E) (δ θ : ℝ) : Prop :=
  (∀ φ : ℝ, φ = θ ∨ φ = -θ → ContinuousOn (fun r => F (point r φ)) (Ioi δ)) ∧
  ContinuousOn (fun φ => F (point δ φ)) (Icc (-θ) θ)

theorem radial_cont {D : Set ℝ} (t : ℝ) (hf : ContinuousOn (fun r => F (point r φ)) D) :
    ContinuousOn (radial t φ F) D := by
  have hh : Continuous (fun r => point r φ) := by unfold point; fun_prop
  exact ((continuousOn_const.mul hh.continuousOn).cexp.smul hf).const_smul _

theorem circular_cont (t : ℝ) (hf : ContinuousOn (fun φ => F (point δ φ)) (Icc (-θ) θ)) :
    ContinuousOn (circular t δ F) (Icc (-θ) θ) := by
  have hh := (arc_cont δ).continuousOn (s := Icc (-θ) θ)
  exact (hh.mul continuousOn_const).smul ((continuousOn_const.mul hh).cexp.smul hf)

theorem onPaths.paired (hf : onPaths F δ R θ) (t : ℝ) :
    ContinuousOn (H9Continue.paired t θ F) (Icc δ R) :=
  (radial_cont t (hf.1 _ (.inl rfl))).sub (radial_cont t (hf.1 _ (.inr rfl)))

theorem onWhole.paired (hf : onWhole F δ θ) (t : ℝ) :
    ContinuousOn (H9Continue.paired t θ F) (Ioi δ) :=
  (radial_cont t (hf.1 _ (.inl rfl))).sub (radial_cont t (hf.1 _ (.inr rfl)))

theorem ray_measurable (hf : onPaths F t⁻¹ R θ) (hg : onWhole G t⁻¹ θ) :
    AEStronglyMeasurable (differencePart t R θ F G).ray (volume.restrict (Ioi (0:ℝ))) := by
  refine AEStronglyMeasurable.restrict (μ := volume) ?_
  exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      (((hf.paired t).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).sub
    ((aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
      ((hg.paired t).aestronglyMeasurable measurableSet_Ioi))

theorem circle_measurable (hf : onPaths F t⁻¹ R θ) (hg : onWhole G t⁻¹ θ) :
    AEStronglyMeasurable (differencePart t R θ F G).arc (volume.restrict (Icc (-θ) θ)) :=
  ((circular_cont t hf.2).sub (circular_cont t hg.2)).aestronglyMeasurable measurableSet_Icc

theorem point_exp_norm (t r φ : ℝ) :
    ‖exp ((t:ℂ)*point r φ)‖ = Real.exp (t*(r*Real.cos φ)) := by
  rw [point_coordinates,norm_exp]
  simp only [line,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,add_re,I_re,mul_zero,add_zero]

theorem radial_norm (t φ : ℝ) (F : ℂ → E) (r : ℝ) :
    ‖radial t φ F r‖ = Real.exp (t*(r*Real.cos φ))*‖F (point r φ)‖ := by
  rw [radial,norm_smul,norm_smul,direction_unit,one_mul,point_exp_norm]

theorem radial_sub (t φ : ℝ) (F G : ℂ → E) (r : ℝ) :
    radial t φ F r - radial t φ G r = radial t φ (fun z => F z-G z) r := by
  rw [radial,radial,radial,smul_sub,smul_sub]

theorem paired_sub (t θ : ℝ) (F G : ℂ → E) (r : ℝ) :
    paired t θ F r - paired t θ G r = paired t θ (fun z => F z-G z) r := by
  unfold paired
  rw [← radial_sub,← radial_sub]
  abel

theorem paired_bound {B : ℝ}
    (hf : ∀ φ, φ = θ ∨ φ = -θ → ‖F (point r φ)‖ ≤ B) :
    ‖paired t θ F r‖ ≤ 2*B*Real.exp (-(-Real.cos θ*t)*r) := by
  refine (norm_sub_le _ _).trans ?_
  rw [radial_norm,radial_norm,Real.cos_neg]
  have hh := (Real.exp_pos (t*(r*Real.cos θ))).le
  refine (add_le_add (mul_le_mul_of_nonneg_left (hf _ (.inl rfl)) hh)
    (mul_le_mul_of_nonneg_left (hf _ (.inr rfl)) hh)).trans_eq ?_
  rw [show -(-Real.cos θ*t)*r = t*(r*Real.cos θ) by ring]
  ring

theorem circular_norm (ht : 0 < t) (φ : ℝ) (F G : ℂ → E) :
    ‖circular t t⁻¹ F φ - circular t t⁻¹ G φ‖ =
      t⁻¹ * (Real.exp (Real.cos φ) * ‖F (point t⁻¹ φ) - G (point t⁻¹ φ)‖) := by
  rw [circular,circular,← smul_sub,← smul_sub,norm_smul,norm_smul,Complex.norm_mul,norm_I,
    mul_one,point_norm (inv_pos.mpr ht).le,point_exp_norm,mul_inv_cancel_left₀ ht.ne']

#print axioms paired_bound

end NonLocalLib.Application.H9Continue
