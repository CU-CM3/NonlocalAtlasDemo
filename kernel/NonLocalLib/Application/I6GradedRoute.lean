module

public import NonLocalLib.Application.I6GradedMomentBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing one nodal value through the star of a vertex
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue
namespace Reference
variable {d : ℕ} {h C : ℝ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]


variable {ι : Type*} {n N : ℕ}

def starMass (K : ι → Chart d h) (P : Finset ι) (f : Field d) :=
  ∑ i ∈ P, (K i).mass f

theorem star_nn (K : ι → Chart d h) (P : Finset ι) (f : Field d) :
    0 ≤ starMass K P f := Finset.sum_nonneg fun i _ => (K i).mass_nn f

theorem star_member (K : ι → Chart d h) {P : Finset ι} {i : ι} (hi : i ∈ P) (f : Field d) :
    (K i).mass f ≤ starMass K P f :=
  Finset.single_le_sum (fun j _ => (K j).mass_nn f) hi

/-- Each step compares two local representations of the same face
moment. An end moment may lie on the Dirichlet boundary. -/
inductive Route (K : ι → Chart d h) (P : Finset ι) (C : ℝ)
    (v : Plane d) (pick : Field d → ℝ) : ℕ → ι → Prop where
  | start {i} (hi : i ∈ P) (D : Moment (K i) C v)
      (endValue : ∀ f, pick f = D.eval f) : Route K P C v pick 0 i
  | next {n i j} (hi : i ∈ P) (hj : j ∈ P) (D : Moment (K i) C v) (E : Moment (K j) C v)
      (matching : ∀ f, D.eval f = E.eval f) (tail : Route K P C v pick n j) :
      Route K P C v pick (n+1) i

def pathFactor (d : ℕ) (C : ℝ) (n : ℕ) := (10:ℝ)^n * momentFactor d C

theorem path_nn (d : ℕ) (C : ℝ) (n : ℕ) : 0 ≤ pathFactor d C n :=
  mul_nonneg (by positivity) (moment_nn _ _)

theorem path_mono (d : ℕ) (C : ℝ) {n m : ℕ} (h : n ≤ m) :
    pathFactor d C n ≤ pathFactor d C m :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (moment_nn _ _)

theorem Route.bound {K : ι → Chart d h} {P : Finset ι} {v : Plane d}
    {pick : Field d → ℝ} {i : ι} (L : Route K P C v pick n i) (f : Field d) :
    (pick f - (K i).affine f v)^2 ≤ pathFactor d C n * h^4 * starMass K P f := by
  induction L with
  | @start i hi D eq =>
    rw [eq,pathFactor,pow_zero,one_mul]
    exact (D.bound f).trans (mul_le_mul_of_nonneg_left (star_member K hi f)
      (mul_nonneg (moment_nn _ _) (by positivity)))
  | @next n i j hi hj D E eq rest ih =>
    have hb := (jump D E f (eq f)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (star_member K hi f) (star_member K hj f))
        (mul_nonneg (mul_nonneg (by norm_num) (moment_nn _ _)) (by positivity)))
    have he : momentFactor d C ≤ pathFactor d C n := by
      simpa only [pathFactor,pow_zero,one_mul] using path_mono d C (Nat.zero_le n)
    have he' := mul_le_mul_of_nonneg_right he (mul_nonneg (by positivity : 0 ≤ h^4) (star_nn K P f))
    have hp : pathFactor d C (n+1) = 10 * pathFactor d C n := by
      unfold pathFactor
      rw [pow_succ]
      ring
    apply (sq_join _ _ ((K j).affine f v)).trans
    rw [hp]
    linarith only [ih,hb,he']

end Reference

end NonLocalLib.Application.I6.Graded
