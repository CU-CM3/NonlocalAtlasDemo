module

public import NonLocalLib.Application.N7Approximation
public import NonLocalLib.Application.N7Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N7 · Assembling the estimate on an aligned one-dimensional partition

Each element has its own first and second derivative representatives.
Consequently no derivative matching is required at interfaces. The
discrete field is affine on each cell. Summation uses a partition of
(0,1] by half-open intervals and Lebesgue measure at the endpoint.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N7.Aligned
open Set MeasureTheory Filter NonLocalLib.Kernel.SupportedShift

structure Grid (ι : Type*) (h R : ℝ) where
  left : ι → ℝ
  len : ι → ℝ
  pos : ∀ j, 0 < len j
  small : ∀ j, len j ≤ h
  shape : ∀ j, h ≤ R * len j
  split : Pairwise fun i j =>
    Disjoint (Ioc (left i) (left i+len i)) (Ioc (left j) (left j+len j))
  cover : (⋃ j, Ioc (left j) (left j+len j)) = Ioc 0 1

namespace Grid

variable {ι : Type*} {h R : ℝ} (m : Grid ι h R)

def localize (f : ℝ → ℝ) (j : ι) (x : ℝ) := f (m.left j+x)

def piecewise [Fintype ι] (f : ι → ℝ → ℝ) := ∑ j, size (f j) (m.len j)

lemma assemble [Fintype ι] {e : ℝ → ℝ} (a : ErrorField e) :
    m.piecewise (m.localize e) = massSq volume e := by
  have h : (∫ x in Icc (0:ℝ) 1, e x ^ 2) = massSq volume e :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [a.zero x hx]; norm_num
  rw [← h,integral_Icc_eq_integral_Ioc,← m.cover,integral_iUnion_fintype
    (fun i => measurableSet_Ioc) m.split (fun _ => a.square.integrableOn)]
  apply Finset.sum_congr rfl
  intro j _
  change (∫ t in (0:ℝ)..m.len j, e (m.left j+t)^2) = _
  rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right (m.pos j).le)]
  exact (intervalIntegral.integral_comp_add_left
    (f := fun x => e x ^ 2) (a := 0) (b := m.len j) (m.left j)).trans (by rw [add_zero])

structure Data (f g p : ℝ → ℝ) (d w : ι → ℝ → ℝ) (A B : ι → ℝ) : Prop where
  smooth : ∀ j, Regular (m.len j) (m.localize f j) (d j) (w j)
  affine : ∀ j, ∀ x ∈ Icc (0:ℝ) (m.len j), m.localize g j x = A j * x + B j
  nodal : ∀ j, ∀ x ∈ Icc (0:ℝ) (m.len j),
    m.localize p j x = segment (m.localize f j) (m.len j) x
  error : ErrorField (f-g)
  interp : ErrorField (f-p)

variable {m} {f g p : ℝ → ℝ} {d w : ι → ℝ → ℝ} {A B : ι → ℝ}

lemma same_mass (m : Grid ι h R) (f g : ℝ → ℝ) (j : ι) (a : ℝ → ℝ)
    (h : ∀ x ∈ Icc (0:ℝ) (m.len j), m.localize g j x = a x) :
    size (m.localize (f-g) j) (m.len j) = distSq (m.localize f j) a (m.len j) := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (m.pos j).le] at hx
  change (m.localize f j x - m.localize g j x)^2 = (m.localize f j x - a x)^2
  rw [h x hx]

theorem Data.approx [Fintype ι] (a : m.Data f g p d w A B) :
    massSq volume (f-p) ≤ h^4*m.piecewise w ∧
    h^2*m.piecewise (fun j t => d j t - A j) ≤
      R^2*(50*h^4*m.piecewise w+48*massSq volume (f-g)) := by
  rw [← m.assemble a.interp,← m.assemble a.error]
  have terms (j : ι) := cell (a.smooth j) (A j) (B j) (m.small j) (m.shape j)
  constructor
  · unfold piecewise
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [m.same_mass f p j _ (a.nodal j)]
    exact (terms j).1
  · unfold piecewise
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [m.same_mass f g j _ (a.affine j)]
    exact (terms j).2

end Grid
end NonLocalLib.Application.N7.Aligned
