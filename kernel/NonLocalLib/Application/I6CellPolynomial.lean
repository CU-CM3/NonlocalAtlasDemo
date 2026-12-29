module
public import NonLocalLib.Kernel.PolynomialRules
public import NonLocalLib.Application.I6FifthLinearCell
public import NonLocalLib.Application.I6FifthInjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · directional polynomials for the inverse inequality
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

/-- A polynomial on every segment from x to z, with the derivative at x
measured in the chord parameter. This applies to affine and tensor bases. -/
structure OnLines (k : ℕ) (f : Plane d → ℝ) (g : Plane d → Plane d) : Prop where
  value : Continuous f
  gradient : Continuous g
  degree : ∀ x z, Degree k (fun t => f (chord x z t))
  slope : ∀ x z, HasDerivAt (fun t => f (chord x z t)) (⟪g x,z-x⟫/2) 0

theorem OnLines.weaken (hf : OnLines k f g) (h : k ≤ l) : OnLines l f g :=
  ⟨hf.value,hf.gradient,fun x z => (hf.degree x z).weaken h,hf.slope⟩

theorem OnLines.const (k : ℕ) (a : ℝ) :
    OnLines (d := d) k (fun _ => a) (fun _ => 0) := by
  refine ⟨continuous_const,continuous_const,fun _ _ => Degree.const _ _,?_⟩
  intro x z
  rw [inner_zero_left,zero_div]
  exact hasDerivAt_const _ _

theorem OnLines.affine (a : ℝ) (v : Plane d) :
    OnLines 1 (linearEval a v) (fun _ => v) := by
  have he (x z : Plane d) : (fun t => linearEval a v (chord x z t)) =
      fun t => (a + ⟪v,x⟫) + (⟪v,z-x⟫/2)*t := by
    funext t
    rw [linearEval,Reference.chord,inner_add_right,real_inner_smul_right,
      inner_sub_right,inner_sub_right]
    ring
  refine ⟨continuous_const.add (continuous_const.inner continuous_id),continuous_const,
    fun x z => ?_,fun x z => ?_⟩
  · rw [he]
    exact Degree.affine _ _
  rw [he]
  simpa only [mul_one] using
    ((hasDerivAt_id' (0:ℝ)).const_mul (⟪v,z-x⟫/2)).const_add (a+⟪v,x⟫)

theorem OnLines.add (hf : OnLines k f g) (hw : OnLines k w q) :
    OnLines k (fun x => f x + w x) (fun x => g x + q x) := by
  refine ⟨hf.value.add hw.value,hf.gradient.add hw.gradient,
    fun x z => (hf.degree x z).add (hw.degree x z),fun x z => ?_⟩
  rw [inner_add_left,add_div]
  exact (hf.slope x z).add (hw.slope x z)

theorem OnLines.smul (hf : OnLines k f g) (a : ℝ) :
    OnLines k (fun x => a * f x) (fun x => a • g x) := by
  refine ⟨continuous_const.mul hf.value,(continuous_const (y := a)).smul hf.gradient,
    fun x z => (hf.degree x z).const_mul a,fun x z => ?_⟩
  rw [real_inner_smul_left,mul_div_assoc]
  exact (hf.slope x z).const_mul a

theorem OnLines.mul (hf : OnLines k f g) (hw : OnLines l w q) :
    OnLines (k+l) (fun x => f x * w x) (fun x => w x • g x + f x • q x) := by
  refine ⟨hf.value.mul hw.value,(hw.value.smul hf.gradient).add (hf.value.smul hw.gradient),
    fun x z => (hf.degree x z).mul (hw.degree x z),fun x z => ?_⟩
  have h := (hf.slope x z).mul (hw.slope x z)
  rw [chord_zero] at h
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
    show (w x * ⟪g x,z-x⟫ + f x * ⟪q x,z-x⟫)/2 =
      ⟪g x,z-x⟫/2 * w x + f x * (⟪q x,z-x⟫/2) by ring]
  exact h

#print axioms OnLines.weaken
#print axioms OnLines.const
#print axioms OnLines.affine
#print axioms OnLines.add
#print axioms OnLines.smul
#print axioms OnLines.mul

end NonLocalLib.Application.I6.Graded.Fifth.Inverse
