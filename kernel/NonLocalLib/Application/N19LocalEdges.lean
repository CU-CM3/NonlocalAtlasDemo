module

public import NonLocalLib.Application.N19LocalInterpolation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Local
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]
    {u v A c p B D hx hy X Y : ℝ}

variable {b : ι → H} {l : ι → V}

/-- For one axis, pair the vertices of a tensor cell. Integral by parts
in that axis gives a moment of the directional derivative. Here b is
the dual vector of the scaled flux between the two nodal densities.
For a constrained endpoint the corresponding nodal value is zero. -/
structure Edge (ι : Type*) [Fintype ι] (H V : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A c : ℝ) where
  lo : ι → ℝ
  hi : ι → ℝ
  size : ℝ
  pos : 0 < size
  test : ι → H
  shape : ι → V
  w : H
  R : H →ₗ[ℝ] V
  restrict : ∀ f, ‖R f‖ ≤ ‖f‖
  lowerShape : ι → V
  upperShape : ι → V
  oppose : ∀ i, lowerShape i = -upperShape i
  scaling : ∀ i, size • upperShape i = shape i
  flux : ∀ i, hi i - lo i = size * ⟪w,test i⟫
  control : Scaled test shape A c

namespace Edge
variable (q : Edge ι H V A c)

def derivative :=
  ∑ i, q.lo i • q.lowerShape i + ∑ i, q.hi i • q.upperShape i

lemma pairs : q.derivative = action q.test q.shape q.w := by
  unfold derivative action
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [q.oppose,smul_neg,add_comm,← sub_eq_add_neg,← sub_smul,q.flux,mul_comm,
    mul_smul,q.scaling]

lemma bound : ‖q.derivative‖ ≤ cost ι A c * ‖q.w‖ := by
  rw [q.pairs]
  exact stable q.control.bounds _

def exactUnit (e : H) :=
  (∀ i, ⟪e,q.test i⟫ = 1) ∧ (∑ i, q.shape i = q.R e)

def interiorCost (e : H) (P : ℝ) : Prop := ∃ r : ℝ, ‖q.w-r • e‖ ≤ P

lemma normal (e : H) (one : q.exactUnit e) (osc : q.interiorCost e p) :
    ‖q.R q.w-q.derivative‖ ≤ (1+cost ι A c)*p := by
  obtain ⟨r,hr⟩ := osc
  rw [q.pairs]
  exact residual q.control.bounds q.R q.w _ q.restrict (constant q.R e one.1 one.2 r) hr

lemma tangent (trace : ‖q.w‖ ≤ p) :
    ‖q.R q.w-q.derivative‖ ≤ (1+cost ι A c)*p := by
  rw [q.pairs]
  exact residual q.control.bounds q.R q.w 0 q.restrict (by simp [action]) (by simpa using trace)
end Edge

variable {J : Type*} [Fintype J]

def horizontal (f : J → V) : ℝ := √(∑ j, ‖f j‖^2)

lemma gradient (q : Option J → Edge ι H V A c) :
    horizontal (fun j => (q (some j)).derivative) ≤ cost ι A c *
      horizontal (fun j => (q (some j)).w) ∧
    ‖(q none).derivative‖ ≤ cost ι A c * ‖(q none).w‖ := by
  refine ⟨?_,(q none).bound⟩
  unfold horizontal
  have h := cost_pos ι A (q none).control.coeff
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity),Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (q (some j)).bound 2

end NonLocalLib.Application.N19.Local
