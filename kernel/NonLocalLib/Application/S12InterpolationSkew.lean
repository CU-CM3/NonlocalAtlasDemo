module

public import NonLocalLib.Application.S12InterpolationBondStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Skew symmetry of the discrete gradient stencil

The derivative row of any single basis function is
absolutely integrable for the physical bond measure.
Reflection about the origin exchanges the two lattice
sites and reverses the sign of the gradient.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

variable {S : Finset (ι → ℤ)} {δ₀ : ℝ}

def gradientEntry (ν : Measure (ι → ℝ)) (h : ι → ℝ) (i : ι) (j k : ι → ℤ) :=
  gradOp ν i (shape h k) (lattice h j)

omit [DecidableEq ι] in
theorem spike_bound (h : ι → ℝ) (k : ι → ℤ) : BoundedBy (spike h k) 1 := by
  intro x
  unfold spike
  by_cases e : ∀ i, x i = (k i:ℝ)*h i
  · simp [impulse,e]
  obtain ⟨i,ne⟩ := not_forall.mp e
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [impulse,ne])]
  norm_num

theorem gradient_entry_integrable (m : Mesh h Hmax) (q : Moment ν)
    (i : ι) (k : ι → ℤ) (x : ι → ℝ) :
    Integrable (gradRow i (shape h k) x) ν := by
  have d := dim_nonneg ι
  have e := inverse_nonneg m
  rw [← spike_rule m.pos,tensor_RK m.pos]
  exact (trial_lip m (spike_bound h k) zero_le_one).grad_int q (by positivity) i x

omit [DecidableEq ι] in
theorem shape_reverse (h : ι → ℝ) (j k : ι → ℤ) (s : ι → ℝ) :
    shape h k (lattice h j + -s) = shape h j (lattice h k + s) := by
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.neg_apply]
  rw [show lattice h j i + -s i - lattice h k i =
    -(lattice h k i + s i - lattice h j i) by ring,abs_neg]

theorem gradient_skew (q : SymmetricBonds ν δ)
    (h : ι → ℝ) (i : ι) (j k : ι → ℤ) :
    gradientEntry ν h i j k = -gradientEntry ν h i k j := by
  have e : (fun s => gradRow i (shape h k) (lattice h j) (-s)) =
      fun s => -gradRow i (shape h j) (lattice h k) s := by
    have eq : shape h k (lattice h j) = shape h j (lattice h k) := by
      simpa using shape_reverse h j k 0
    funext s
    simp only [gradRow,inc,shape_reverse,eq,Pi.neg_apply,neg_mul]
  unfold gradientEntry gradOp
  rw [← q.flip (gradRow i (shape h k) (lattice h j)),e,integral_neg]

#print axioms gradient_skew

end NonLocalLib.Application.S12.Interpolation
