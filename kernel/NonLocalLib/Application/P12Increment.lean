module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P12 · Comparing two directional extensions at two sites

All four scalar strains below already include division by the square
root of the bond length. Here f is F₁′, not the original pair potential.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P12Increment
open Set

def segment (a b r : ℝ) := b + r*(a-b)

theorem segmentDiff {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (a b c d : ℝ) :
    |segment a b r - segment c d r| ≤ r*|a-c| + (1-r)*|b-d| := by
  rw [show segment a b r - segment c d r = r*(a-c)+(1-r)*(b-d) by
    unfold segment; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.mpr hr.2)]

-- claim: P12-t1@2
/-- Equations (79)–(83). For two sites and two displacements, bound
the weighted force increment by the increment of the strain difference,
the cutoff variation, and the coefficient variation. Uniform bounds
C on F₁″ and L on its Lipschitz constant are inputs. The spatial
Hölder estimates for the four strains and horizon integration remain. -/
theorem fourPoint (f df : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt f (df x) x)
    {C L x y : ℝ} (hf : ∀ z, |df z| ≤ C) (hL : 0 ≤ L)
    (hl : ∀ z w, |df z - df w| ≤ L*|z-w|)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (a b c d : ℝ) :
    |x*(f a - f b) - y*(f c - f d)| ≤
      C*|(a-b)-(c-d)| +
        (C*|x-y| + L*max |a-c| |b-d|) * |c-d| := by
  have hd' (a b r : ℝ) : HasDerivAt (fun t => f (segment a b t))
      (df (segment a b r)*(a-b)) r := by
    have hs : HasDerivAt (segment a b) (a-b) r := by
      unfold segment
      simpa only [one_mul] using
        (((hasDerivAt_id' r).mul_const (a-b)).const_add b)
    exact (hd _).comp r hs
  let F (r : ℝ) := x*f (segment a b r) - y*f (segment c d r)
  let D (r : ℝ) := x*(df (segment a b r)*(a-b))-y*(df (segment c d r)*(c-d))
  have hD (r : ℝ) : HasDerivAt F (D r) r :=
    ((hd' a b r).const_mul x).sub ((hd' c d r).const_mul y)
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one
    (fun t _ => (hD t).continuousAt.continuousWithinAt) (fun t _ => hD t)
  let z := segment a b r
  let w := segment c d r
  have hseg : |z-w| ≤ max |a-c| |b-d| := by
    apply (segmentDiff (Ioo_subset_Icc_self hr) a b c d).trans
    linarith only [mul_le_mul_of_nonneg_left (le_max_left |a-c| |b-d|) hr.1.le,
      mul_le_mul_of_nonneg_left (le_max_right |a-c| |b-d|) (sub_nonneg.mpr hr.2.le)]
  have hcoeff : |x*df z - y*df w| ≤ C*|x-y| + L*max |a-c| |b-d| := by
    rw [show x*df z - y*df w = df z*(x-y)+y*(df z-df w) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    apply add_le_add (mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _))
    apply (mul_le_of_le_one_left (abs_nonneg _) hy).trans
    exact (hl z w).trans (mul_le_mul_of_nonneg_left hseg hL)
  have hsimp : F 1 - F 0 = x*(f a - f b) - y*(f c - f d) := by
    simp only [F, segment, one_mul, zero_mul, add_zero, add_sub_cancel]
    ring
  have hval : D r = F 1 - F 0 := by simpa only [sub_zero, div_one] using he
  rw [← hsimp, ← hval,
    show D r = x*df z*((a-b)-(c-d))+(x*df z-y*df w)*(c-d) by
      change x*(df z*(a-b))-y*(df w*(c-d)) = _; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul (x * _), abs_mul (x*_ - _), abs_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) hx).trans (hf z)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _))
#print axioms fourPoint

end NonLocalLib.Application.P12Increment
