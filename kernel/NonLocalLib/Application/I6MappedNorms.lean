module
public import NonLocalLib.Application.I6MappedCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Jacobian-weighted comparison with the reference polynomial
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Inverse
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

open NonLocalLib.Kernel.PolynomialSample Metric
variable {k l : ℕ} {f w : Plane d → ℝ} {g q : Plane d → Plane d}

variable {Ω : Set (Plane d)} {a : ℝ}
variable {m : MapCell Ω a}

theorem MapCell.compact (m : MapCell Ω a) : IsCompact Ω := by
  rw [← m.onto]
  exact m.K.compact.image_of_continuousOn (fun x hx => (m.diff x hx).continuousWithinAt)

theorem MapCell.pull (m : MapCell Ω a) (hf : Continuous f) :
    IntegrableOn (fun x => |(m.jac x).det| * f (m.φ x)) m.K.cell ∧
    (∫ y in Ω, f y) = ∫ x in m.K.cell, |(m.jac x).det| * f (m.φ x) := by
  have hi : IntegrableOn f Ω := hf.continuousOn.integrableOn_compact m.compact
  rw [← m.onto] at hi
  exact ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    m.K.compact.measurableSet m.diff m.inj f).mp hi,
    (congrArg (fun E => ∫ y in E, f y) m.onto.symm).trans <|
      integral_image_eq_integral_abs_det_fderiv_smul volume
    m.K.compact.measurableSet m.diff m.inj f⟩

theorem MapCell.gradient (m : MapCell Ω a) (hg : Continuous g) (hq : Continuous q)
    (he : ∀ x ∈ m.K.cell, (m.jac x).adjoint (g (m.φ x)) = q x) :
    a^2 * (∫ y in Ω, ‖g y‖^2) ≤ m.lo * m.r^2 * ∫ x in m.K.cell, ‖q x‖^2 := by
  obtain ⟨hi,hu⟩ := m.pull (f := fun y => ‖g y‖^2) (hg.norm.pow 2)
  rw [hu,← integral_const_mul,← integral_const_mul]
  apply setIntegral_mono_on (hi.const_mul _) (((hq.norm.pow 2).continuousOn.integrableOn_compact
    m.K.compact).const_mul _) m.K.compact.measurableSet
  intro x hx
  simp only [Pi.pow_apply,← he x hx]
  exact m.distortion hx _

theorem MapCell.value (m : MapCell Ω a) (hf : Continuous f) (hw : Continuous w)
    (he : ∀ x ∈ m.K.cell, f (m.φ x) = w x) :
    m.lo * (∫ x in m.K.cell, w x ^ 2) ≤ ∫ y in Ω, f y ^ 2 := by
  obtain ⟨hi,hu⟩ := m.pull (f := fun y => f y ^ 2) (hf.pow 2)
  rw [hu,← integral_const_mul]
  apply setIntegral_mono_on (((hw.pow 2).continuousOn.integrableOn_compact
    m.K.compact).const_mul _) hi m.K.compact.measurableSet
  intro x hx
  rw [he x hx]
  exact mul_le_mul_of_nonneg_right (m.bounds x hx).1 (sq_nonneg _)

#print axioms MapCell.compact
#print axioms MapCell.pull
#print axioms MapCell.gradient
#print axioms MapCell.value

end NonLocalLib.Application.I6.Graded.Fifth.Inverse
