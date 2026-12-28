module

public import NonLocalLib.Application.P5Norm
public import NonLocalLib.Kernel.AverageLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · A bound for the signed perturbation pairing

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Theorem 3.4. Estimate the two-point term by the L¹ norm of the
profile extended to the full ambient space. This estimate also applies
to the truncation error of a sign-changing profile.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω : Set (V d)}

open BoundedAverage
variable {a : ℝ → ℝ} {M N : ℝ}

abbrev H (Ω : Set (V d)) := Lp (V d) 2 (fieldMeasure Ω)
abbrev both (Ω : Set (V d)) := (fieldMeasure Ω).prod (fieldMeasure Ω)

def upper (a : ℝ → ℝ) (u : H Ω) (p : V d × V d) :=
  |a ‖p.2-p.1‖| * ‖u p.1‖ ^ 2

def mixedDensity (a : ℝ → ℝ) (v u : H Ω) (p : V d × V d) :=
  a ‖p.2-p.1‖ * ⟪v p.1,u p.2⟫

def total (d : ℕ) (a : ℝ → ℝ) := ∫ z : V d, |a ‖z‖|

theorem upper_estimate (hm : Measurable a)
    (hi : Integrable (profile (d:=d) a) volume) (u : H Ω) :
    Integrable (upper a u) (both Ω) ∧
    (∫ p, upper a u p ∂both Ω) ≤ total d a * ‖u‖ ^ 2 := by
  let w (x y : V d) := |a ‖y-x‖|
  have hI : Integrable (fun z : V d => |a ‖z‖|) volume := hi.abs
  have hr (x : V d) : Integrable (w x) (fieldMeasure Ω) :=
    (hI.comp_sub_right x).integrableOn
  have ha (x : V d) : Interaction.net (fieldMeasure Ω) w x ≤ total d a := by
    refine (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun y => abs_nonneg (a ‖y-x‖))) (hI.comp_sub_right x)).trans_eq ?_
    exact integral_sub_right_eq_self (fun z : V d => |a ‖z‖|) x
  have hw : StronglyMeasurable (Function.uncurry w) :=
    (hm.norm.comp (measurable_snd.sub measurable_fst).norm).stronglyMeasurable
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have he : Integrable (upper a u) (both Ω) :=
    weighted_endpoint hw (fun _ _ => abs_nonneg _) hr ha hu
  refine ⟨he,?_⟩
  rw [integral_prod _ he,← integral_norm_sq,← integral_const_mul]
  apply integral_mono he.integral_prod_left (hu.const_mul _)
  intro x
  change (∫ y, w x y * ‖u x‖ ^ 2 ∂fieldMeasure Ω) ≤ _
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (ha x) (sq_nonneg _)

theorem mixed_control (hm : Measurable a)
    (hi : Integrable (profile (d:=d) a) volume) (v u : H Ω) :
    Integrable (mixedDensity a v u) (both Ω) ∧
    |∫ p, mixedDensity a v u p ∂both Ω| ≤ total d a * (‖v‖ ^ 2 + ‖u‖ ^ 2) := by
  obtain ⟨iu,bu⟩ := upper_estimate hm hi u
  obtain ⟨iv,bv⟩ := upper_estimate hm hi v
  have hh (p : V d × V d) :
      ‖mixedDensity a v u p‖ ≤ upper a v p + upper a u p.swap := by
    rw [mixedDensity,Real.norm_eq_abs,abs_mul,upper,upper,Prod.fst_swap,Prod.snd_swap,
      norm_sub_rev p.1 p.2,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖v p.1‖ - ‖u p.2‖)]
  have hma : Measurable (mixedDensity a v u) :=
    (hm.comp (measurable_snd.sub measurable_fst).norm).mul
      (((Lp.stronglyMeasurable v).measurable.comp measurable_fst).inner
       ((Lp.stronglyMeasurable u).measurable.comp measurable_snd))
  have hsum := iv.add iu.swap
  have ht : Integrable (mixedDensity a v u) (both Ω) :=
    hsum.mono' hma.aestronglyMeasurable (ae_of_all _ hh)
  refine ⟨ht,?_⟩
  rw [← Real.norm_eq_abs,mul_add]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono ht.norm hsum hh).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add iv iu.swap]
  simp only [Function.comp_apply,integral_prod_swap]
  exact add_le_add bv bu

#print axioms mixed_control

end NonLocalLib.Application.P5
