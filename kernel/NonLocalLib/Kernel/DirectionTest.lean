module
public import NonLocalLib.Kernel.TestTube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The directional weak identity on product tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}
open NonLocalLib.Kernel.SliceLimit (Test jumps)
open scoped ContDiff
variable {a b : ℝ} {D : Set E} {w f g : E → ℝ}

variable {v : Screen e → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cylinder_smooth (q : Test (Icc a b)) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (cylinder e v q.φ) :=
  (hv.comp (screenMap e).contDiff).mul (q.regular.comp (innerSL ℝ e).contDiff)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cylinder_derivative (he : ‖e‖ = 1) (q : Test (Icc a b)) (hv : ContDiff ℝ 1 v)
    (z : Screen e) (t : ℝ) :
    fderiv ℝ (cylinder e v q.φ) (point e z t) e = v z * q.d t := by
  have hl : HasDerivAt (point e z) e t := by
    unfold point
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const e).const_add z.val)
  have hd := ((cylinder_smooth q hv).differentiable one_ne_zero
    (point e z t)).hasFDerivAt.comp_hasDerivAt t hl
  have hx : cylinder e v q.φ ∘ point e z = fun s => v z * q.φ s :=
    funext (cylinder_val he v q.φ z)
  rw [hx] at hd
  exact hd.unique ((q.deriv t).const_mul (v z))

/-- A weak derivative in direction e, split into a volume density and
a density with respect to the projected surface measure. -/
structure Directional (k : ℕ) (D J : Set E) (N : E → E) (e : E)
    (w f g : E → ℝ) : Prop where
  domain : IsOpen D
  oriented : Oriented k J N
  inside : J ⊆ D
  fun_int : Integrable w volume
  vol_int : Integrable f volume
  meas : Measurable g
  surf_int : Integrable g (projected k J N e)
  weak : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
    -(∫ x, w x * fderiv ℝ φ x e) = (∫ x, f x * φ x) +
      ∫ x, g x * φ x ∂projected k J N e

theorem Directional.product (h : Directional k D J N e w f g) (he : ‖e‖ = 1)
    (q : Test (Icc a b)) (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ tube D e a b) :
    -(∫ x, w x * cylinder e v q.d x) = (∫ x, f x * cylinder e v q.φ x) +
      ∫ x, g x * cylinder e v q.φ x ∂projected k J N e := by
  obtain ⟨hm,hb⟩ := cylinder_support he q hc hs
  have hd : (fun x => fderiv ℝ (cylinder e v q.φ) x e) = cylinder e v q.d := by
    funext x
    obtain ⟨⟨t,z⟩,rfl⟩ := (frame he).surjective x
    rw [frame_apply,cylinder_derivative he q hv,cylinder_val he]
  have hh := h.weak _ (cylinder_smooth q hv) hm hb
  simp_rw [← hd]
  exact hh

#print axioms cylinder_smooth
#print axioms cylinder_derivative
#print axioms Directional.product

end NonLocalLib.Kernel.Slicing
