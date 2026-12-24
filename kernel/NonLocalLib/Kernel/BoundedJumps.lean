module

public import NonLocalLib.Kernel.JumpSpace
public import NonLocalLib.Kernel.Interaction
public import NonLocalLib.Kernel.BondHistory
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrable kernels on the graph domain

A uniform mass bound gives the whole L² space as displacement domain.
The edge integrability needed to apply the jump estimate follows from
the assumptions here. No prior finiteness of bond energy is imposed.
-/

@[expose] public section

open MeasureTheory Function
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Kernel.JumpSpace

open Interaction BondHistory

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure X} [SFinite μ] {w : X → X → ℝ} {M : ℝ}

theorem weighted_endpoint (hw : StronglyMeasurable (uncurry w))
    (hp : ∀ x y, 0 ≤ w x y) (hi : ∀ x, Integrable (w x) μ)
    (hm : ∀ x, net μ w x ≤ M) {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun z : X × X => w z.1 z.2 * f z.1) (μ.prod μ) := by
  have hmeas : AEStronglyMeasurable (fun z : X × X => w z.1 z.2 * f z.1) (μ.prod μ) :=
    hw.aestronglyMeasurable.mul hf.1.comp_fst
  refine (integrable_prod_iff hmeas).mpr ⟨ae_of_all _ (fun x => (hi x).mul_const (f x)), ?_⟩
  apply (hf.norm.const_mul M).mono' hmeas.norm.integral_prod_right'
  filter_upwards with x
  have hrow : 0 ≤ net μ w x := integral_nonneg (hp x)
  have he : (∫ y, ‖w x y * f x‖ ∂μ) = net μ w x * ‖f x‖ := by
    simp_rw [norm_mul, Real.norm_of_nonneg (hp x _)]
    exact integral_mul_const _ _
  rw [he, Real.norm_of_nonneg (mul_nonneg hrow (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hm x) (norm_nonneg _)

/-- Encode a weight inside a linear edge functional. -/
def coefficient (w : X → X → ℝ) (e : X × X → E) (p : X × X) :=
  √(w p.1 p.2) • e p

omit [MeasurableSpace X] in
theorem square_jump {e : X × X → E} (hp : ∀ x y, 0 ≤ w x y)
    (u : X → E) (p : X × X) :
    jump (coefficient w e) u p ^ 2 = w p.1 p.2 * jump e u p ^ 2 := by
  rw [jump, coefficient, real_inner_smul_right, mul_pow, Real.sq_sqrt (hp _ _)]
  rfl

theorem measurable_jump {e : X × X → E} {u : X → E}
    (he : StronglyMeasurable e) (hu : StronglyMeasurable u) :
    StronglyMeasurable (jump e u) :=
  ((hu.comp_measurable measurable_fst).sub (hu.comp_measurable measurable_snd)).inner he

omit [SFinite μ] in
theorem integral_norm_sq (u : Lp E 2 μ) : (∫ x, ‖u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem full_domain (hw : StronglyMeasurable (uncurry w))
    (hs : ∀ x y, w y x = w x y) (hp : ∀ x y, 0 ≤ w x y)
    (hi : ∀ x, Integrable (w x) μ) (hm : ∀ x, net μ w x ≤ M)
    {e : X × X → E} (he : StronglyMeasurable e) (hb : ∀ p, ‖e p‖ ≤ 1)
    (u : Lp E 2 μ) :
    MemLp (jump (coefficient w e) u) 2 (μ.prod μ) ∧
    (∫ p, jump (coefficient w e) u p ^ 2 ∂μ.prod μ) ≤ 4 * M * ‖u‖ ^ 2 := by
  let f := fun x => ‖u x‖ ^ 2
  let g := fun p : X × X => w p.1 p.2 * f p.1
  have hu : Integrable f μ :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.stronglyMeasurable u).aestronglyMeasurable).mp (Lp.memLp u)
  have hg : Integrable g (μ.prod μ) := weighted_endpoint hw hp hi hm hu
  have hj (p : X × X) : |jump e u p| ≤ ‖u p.1 - u p.2‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb p))
  have hmj := measurable_jump he (Lp.stronglyMeasurable u)
  have hed : Integrable (fun p : X × X => w p.1 p.2 * jump e u p ^ 2) (μ.prod μ) := by
    have hmeas := (hw.mul (hmj.pow 2)).aestronglyMeasurable (μ := μ.prod μ)
    apply ((hg.add hg.swap).const_mul 2).mono' hmeas
    filter_upwards with p
    have hx : jump e u p ^ 2 ≤ 2 * (f p.1 + f p.2) := by
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) ((hj p).trans (norm_sub_le _ _)) 2
      rw [sq_abs] at h₁
      unfold f
      nlinarith [sq_nonneg (‖u p.1‖ - ‖u p.2‖)]
    change ‖w p.1 p.2 * jump e u p ^ 2‖ ≤ 2 * (w p.1 p.2 * f p.1 + w p.2 p.1 * f p.2)
    rw [Real.norm_of_nonneg (mul_nonneg (hp _ _) (sq_nonneg _)), hs p.1 p.2]
    exact (mul_le_mul_of_nonneg_left hx (hp _ _)).trans_eq (by ring)
  have ha : StronglyMeasurable (coefficient w e) := (Real.continuous_sqrt.comp_stronglyMeasurable
    hw).smul he
  constructor
  · rw [memLp_two_iff_integrable_sq (measurable_jump ha (Lp.stronglyMeasurable u)).aestronglyMeasurable]
    simpa only [square_jump hp] using hed
  · simp_rw [square_jump hp]
    rw [integral_prod _ hed, ← integral_norm_sq]
    exact jump_bound (j := fun x y => jump e u (x,y)) hs hp (ae_of_all _ hm)
      (fun x y => hj (x,y)) hu hg hed

end NonLocalLib.Kernel.JumpSpace
