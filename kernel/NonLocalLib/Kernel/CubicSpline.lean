module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Four-point cubic B-spline on a unit cell

The physical coordinate is x = x₀ + h t. The slots correspond to the
nodes numbered −1, 0, 1, 2. Bounds on derivative stencils use their
representation by convex averages of first and second differences.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.CubicSpline

def value (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  ((1 - t) ^ 3 * f (-1) + (4 - 6 * t ^ 2 + 3 * t ^ 3) * f 0 +
    (4 - 6 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * f 1 + t ^ 3 * f 2) / 6

def slope (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 - t) ^ 2 / 2 * (f 0 - f (-1)) +
    (1 / 2 + t - t ^ 2) * (f 1 - f 0) + t ^ 2 / 2 * (f 2 - f 1)

def curvature (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 - t) * (f (-1) - 2 * f 0 + f 1) + t * (f 0 - 2 * f 1 + f 2)

theorem derivatives (t : ℝ) (f : ℝ → ℝ) :
    HasDerivAt (fun s => value s f) (slope t f) t ∧
    HasDerivAt (fun s => slope s f) (curvature t f) t := by
  have h := hasDerivAt_id' t
  have g := h.const_sub 1
  constructor
  · have h1 := ((g.pow 3).mul_const (f (-1)))
    have h2 := (((h.pow 2).const_mul 6).const_sub 4).fun_add ((h.pow 3).const_mul 3)
    have h3 := (((g.pow 2).const_mul 6).const_sub 4).fun_add ((g.pow 3).const_mul 3)
    have h4 := (h.pow 3).mul_const (f 2)
    have d := (((h1.fun_add (h2.mul_const (f 0))).fun_add
      (h3.mul_const (f 1))).fun_add h4).div_const 6
    convert d using 1
    · funext s
      simp only [value, Pi.pow_apply]
    · unfold slope
      ring
  · have h1 := ((g.pow 2).div_const 2).mul_const (f 0 - f (-1))
    have h2 := ((h.const_add (1/2)).fun_sub (h.pow 2)).mul_const (f 1 - f 0)
    have h3 := ((h.pow 2).div_const 2).mul_const (f 2 - f 1)
    convert (h1.fun_add h2).fun_add h3 using 1
    · funext s
      simp only [slope, Pi.pow_apply]
    · unfold curvature
      ring

/-- Control the four samples only. No global boundedness is needed. -/
def Bound (f : ℝ → ℝ) (B : ℝ) : Prop :=
  |f (-1)| ≤ B ∧ |f 0| ≤ B ∧ |f 1| ≤ B ∧ |f 2| ≤ B

private theorem central {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) :
    0 ≤ 4 - 6 * t ^ 2 + 3 * t ^ 3 := by
  have h2 : 0 ≤ (1 - t) * (1 - t) := mul_self_nonneg _
  nlinarith only [mul_nonneg (sub_nonneg.mpr h') (sq_nonneg t), h2,
    mul_nonneg h (sq_nonneg (1 - t)), mul_nonneg h (sub_nonneg.mpr h')]

theorem value_bound {t B : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : Bound f B) : |value t f| ≤ B := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf
  have hb := sub_nonneg.mpr ht'
  have hc := central ht ht'
  have hd := central hb (sub_le_self _ ht)
  unfold value
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).2
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  simp only [abs_mul, abs_of_nonneg (pow_nonneg hb 3), abs_of_nonneg hc,
    abs_of_nonneg hd, abs_of_nonneg (pow_nonneg ht 3)]
  exact (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hb 3))
    (mul_le_mul_of_nonneg_left h₂ hc)) (mul_le_mul_of_nonneg_left h₃ hd))
    (mul_le_mul_of_nonneg_left h₄ (pow_nonneg ht 3))).trans_eq (by ring)

theorem slope_bound {t B : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : Bound f B) : |slope t f| ≤ 2 * B := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf
  have hdiff {x y : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) : |x - y| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith)
  have hm : 0 ≤ 1 / 2 + t - t ^ 2 := by nlinarith
  unfold slope
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg
    (by positivity : 0 ≤ (1 - t) ^ 2 / 2), abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
  exact (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hdiff h₂ h₁) (by positivity))
    (mul_le_mul_of_nonneg_left (hdiff h₃ h₂) hm))
    (mul_le_mul_of_nonneg_left (hdiff h₄ h₃) (by positivity))).trans_eq (by ring)

theorem curvature_bound {t B : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : Bound f B) : |curvature t f| ≤ 4 * B := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf
  have hdiff {x y z : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) (hz : |z| ≤ B) :
      |x - 2 * y + z| ≤ 4 * B := by
    apply abs_le.mpr
    rcases abs_le.mp hx with ⟨_,_⟩
    rcases abs_le.mp hy with ⟨_,_⟩
    rcases abs_le.mp hz with ⟨_,_⟩
    constructor <;> linarith
  unfold curvature
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg ht]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hdiff h₁ h₂ h₃) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (hdiff h₂ h₃ h₄) ht)).trans_eq (by ring)


/-- A physical Taylor polynomial at the evaluation point, evaluated at the
neighbour numbered j. The first two derivatives are b and c. -/
def jet (h t a b c d j : ℝ) : ℝ :=
  a + b * (h * (j - t)) + c * (h * (j - t)) ^ 2 / 2 + d * (h * (j - t)) ^ 3 / 6

theorem synchronized {t h : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : 0 < h)
    (f : ℝ → ℝ) (a b c d : ℝ) {A B C : ℝ}
    (h0 : Bound (fun j => f j - jet h t a b 0 0 j) (A * h ^ 2))
    (h1 : Bound (fun j => f j - jet h t a b c 0 j) (B * h ^ 3))
    (h2 : Bound (fun j => f j - jet h t a b c d j) (C * h ^ 4)) :
    |value t f - a| ≤ A * h ^ 2 ∧
    |slope t f / h - b| ≤ 2 * B * h ^ 2 ∧
    |curvature t f / h ^ 2 - c| ≤ 4 * C * h ^ 2 := by
  have v := value_bound ht ht' h0
  have w := slope_bound ht ht' h1
  have u := curvature_bound ht ht' h2
  refine ⟨?_, ?_, ?_⟩
  · rw [show value t f - a = value t (fun j => f j - jet h t a b 0 0 j) by
      unfold value jet; ring]
    exact v
  · rw [div_sub' hh.ne', abs_div, abs_of_pos hh, div_le_iff₀ hh]
    rw [show slope t f - h * b = slope t (fun j => f j - jet h t a b c 0 j) by
      unfold slope jet; ring]
    exact w.trans_eq (by ring)
  · have hh2 := sq_pos_of_pos hh
    rw [div_sub' hh2.ne', abs_div, abs_of_pos hh2, div_le_iff₀ hh2]
    rw [show curvature t f - h ^ 2 * c =
        curvature t (fun j => f j - jet h t a b c d j) by unfold curvature jet; ring]
    exact u.trans_eq (by ring)

end NonLocalLib.Kernel.CubicSpline
