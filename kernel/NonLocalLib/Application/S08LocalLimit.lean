module

public import NonLocalLib.Application.S08Consistency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# S08 · Uniform mixed-boundary estimate

The revision replaces unquantified regularity and geometry by an explicit
jet, an exterior continuation and tests on the first four row moments.
Both the residual and the comparison bound follow from these tests.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S08.Moments
open NonLocalLib.Kernel.Boundary MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {x : X} {κ : X → Measure X} {Ω : Set X}
    {u v : X → ℝ}

lemma admissible_sub (hu : Admissible κ Ω u) (hv : Admissible κ Ω v) :
    Admissible κ Ω (u - v) := by
  intro y hy
  have a := hu y hy
  have b := hv y hy
  simp only [Row, one_mul] at a b
  have he : ∀ t, (u - v) y - (u - v) t = (u y - u t) - (v y - v t) := by
    intro t
    simp only [Pi.sub_apply]
    ring
  simp only [Row, he, one_mul]
  exact a.sub b

lemma difference_row (hu : Admissible κ Ω u) (hv : Admissible κ Ω v) (hx : x ∈ Ω) :
    jump κ (u-v) x = jump κ u x - jump κ v x := by
  unfold jump diffusion
  rw [← integral_sub (hu _ hx) (hv _ hx)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pi.sub_apply, one_mul]
  ring

variable [TopologicalSpace X] [CompactSpace X] {Z : X → Frame X}
    {q φ f : X → ℝ} {δ B K D A : ℝ}

structure Geometry (κ : X → Measure X) (Ω : Set X) (Z : X → Frame X)
    (q φ : X → ℝ) (δ B K D : ℝ) : Prop where
  radius : 0 < δ
  constant : 0 ≤ B
  size : 1 ≤ K
  small : 9*K*B*δ^2 ≤ 1
  rows : ∀ x ∈ Ω, Stencil (κ x) (Z x) (q x) δ B
  continuous : Continuous φ
  admissible : Admissible κ Ω φ
  bounded : ∀ x, φ x ∈ Icc 0 D
  quadratic : ∀ x ∈ Ω, Quadratic (κ x) (Z x) φ x K

omit [CompactSpace X] in
lemma Geometry.control (h : Geometry κ Ω Z q φ δ B K D) (hx : x ∈ Ω) :
    1 + (Z x).F ≤ -jump κ φ x :=
  contrast (h.rows _ hx) h.size h.small (h.admissible _ hx) (h.quadratic _ hx)

omit [CompactSpace X] in
lemma Geometry.strict (h : Geometry κ Ω Z q φ δ B K D) (x : X) (hx : x ∈ Ω) :
    jump κ φ x < 0 :=
  neg_pos.mp ((add_pos_of_pos_of_nonneg zero_lt_one (h.rows x hx).sign).trans_le (h.control hx))

lemma factor_nonneg (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ factor A B := by
  unfold factor
  positivity

-- claim: S08-result-2@2
/-- Theorem 4.5, (4.22), pp. S830–S834, in the corrected moment class.
The comparison is with the local field including its matching exterior
continuation. No zero extension of a nonflat Dirichlet trace is used. -/
theorem mixed_local_limit (h : Geometry κ Ω Z q φ δ B K D) (ha : 0 ≤ A)
    (hu : Admissible κ Ω u) (hv : Admissible κ Ω v) (he : Continuous (u-v))
    (boundary : ∀ x ∉ Ω, u x = v x)
    (equation : ∀ x ∈ Ω, jump κ u x = q x * f x)
    (smooth : ∀ x ∈ Ω, LocalJet (κ x) (Z x) v x (-f x) δ A) (x : X) :
    |u x - v x| ≤ (factor A B * D) * δ^2 := by
  let C := factor A B * δ^2
  have pos : 0 ≤ C := mul_nonneg (factor_nonneg ha h.constant) (sq_nonneg _)
  have init (x : X) : |(0:ℝ)| ≤ C * (D - φ x) := by
    rw [abs_zero]
    exact mul_nonneg pos (sub_nonneg.mpr (h.bounded _).2)
  have bound : |(u-v) x| ≤ C * (D-φ x) := by
    apply barrier_step (q := fun _ => 0) (old := fun _ => 0) zero_lt_one
      (fun _ _ => le_rfl) h.continuous he h.admissible (admissible_sub hu hv)
      (fun y => (h.bounded y).2) h.strict (fun y _ => init y) _ _ x
    · intro y hy
      rw [Pi.sub_apply, boundary y hy, sub_self]
      exact init y
    · intro y hy
      rw [zero_mul, zero_add, one_mul, one_mul, difference_row hu hv hy, equation y hy,
        abs_sub_comm]
      have k := consistency (h.rows _ hy) ha (hv y hy) (smooth y hy)
      rw [mul_neg, ← sub_eq_add_neg] at k
      apply k.trans
      rw [weight, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.control hy) pos
  rw [mul_right_comm]
  exact bound.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (h.bounded x).1) pos)

#print axioms mixed_local_limit
end NonLocalLib.Application.S08.Moments
