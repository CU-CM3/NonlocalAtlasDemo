module

public import NonLocalLib.Application.N19Cubic
public import NonLocalLib.Application.N19Strips
public import NonLocalLib.Kernel.Grading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Common energy and spectral inputs for the three meshes.
The vector F bound is independent of the triangulation. -/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Extension
open NonLocalLib.Application.N10.Cylinder

variable {E X H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {μ : Measure ℝ} {Y k B d ε : ℝ}

open NonLocalLib.Application.N19.Spectral NonLocalLib.Kernel.Extension Set

variable {S : Slices E X H G μ Y k} {u V : E} {A : Submodule ℝ E}
    {s F C h : ℝ} {b : HilbertBasis ℕ ℝ H} {e : ℕ → ℝ} {f : H}

structure Problem (S : Slices E X H G μ Y k) (A : Submodule ℝ E)
    (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s : ℝ) (u V : E) (f : H) (F : ℝ) where
  order : s ∈ Ioo (0:ℝ) 1
  eigen : ∀ n, 0 < e n
  gap : ∀ n, k^2 ≤ e n
  positive : 0 < k
  tall : 2 ≤ Y
  coeff : Resolves b e s f (S.B u)
  reg : NonLocalLib.Kernel.Extension.Finite (1-s) e (coord b f)
  data : ‖f‖ ≤ F
  regular : sobolev b e (1-s) f ≤ F^2
  load : G →L[ℝ] ℝ
  dual : ‖load‖ * ‖S.tr‖ ≤ F
  full : ∀ w, ⟪u,w⟫ = load (S.tr w)
  subset : A ≤ S.M
  mem : V ∈ A
  discrete : ∀ w ∈ A, ⟪V,w⟫ = load (S.tr w)

def regularPart (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s : ℝ) (U : ℝ → H) :=
  ∑' n, ∫ y in Ioi 0, mixed b e s U n y

namespace Problem

variable (P : Problem S A b e s u V f F)
include P

lemma pos : 0 ≤ F := (norm_nonneg f).trans P.data

lemma part : regularPart b e s (S.B u) ≤ constant s * F^2 := by
  rw [regularPart,(mixed_total P.order P.eigen P.coeff P.reg).tsum_eq]
  exact mul_le_mul_of_nonneg_left P.regular (constant_pos P.order).le

lemma compare {W : E} (member : W ∈ A) :
    ‖u-V‖ ≤ pref k * exp (-k*Y/4) * (‖P.load‖ * ‖S.tr‖) + ‖trimmed S u-W‖ := by
  have e := best (d := 1) S P.load u V (by simpa using P.full)
    A P.mem (by simpa using P.discrete) W member
  have t := (trim P.positive P.tall S P.load u P.full).2
  exact e.trans ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add t le_rfl))

lemma baseCost {z : ℝ} (hz : 0 < z) :
    base s z (S.B u) ≤ bottom s * z^(2*s) * F^2 := by
  have p : 0 ≤ bottom s := div_nonneg (sq_nonneg _) (by linarith only [P.order.1])
  exact (base_bound P.order P.eigen P.coeff hz).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) P.data 2) (by positivity))

end Problem

end NonLocalLib.Application.N19.Extension
