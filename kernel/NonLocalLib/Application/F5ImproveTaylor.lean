module

public import NonLocalLib.Application.F5SlabCylinder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, uniform quadratic error for the translated radial weight
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def broad (n : ℕ) := (1/4:ℝ)/(1/4:ℝ)^n

def shrinkRadius (D : ℝ) := min (1/16:ℝ) (1/(8*D))

theorem broad_pos (n : ℕ) : 0 < broad n := by unfold broad; positivity

theorem shrink_bounds (hD : 0 < D) :
    0 < shrinkRadius D ∧ shrinkRadius D ≤ 1/16 ∧ D*shrinkRadius D ≤ 1/8 := by
  refine ⟨by unfold shrinkRadius; positivity,min_le_left _ _,?_⟩
  have h' := (le_div_iff₀ (by positivity : (0:ℝ) < 8*D)).mp
    (show shrinkRadius D ≤ 1/(8*D) from min_le_right _ _)
  linarith

def UniformSlope (f : X → ℝ) (L : ℝ) :=
  (∀ y, ‖fderiv ℝ f y‖ ≤ L) ∧
  ∀ z y, ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ L * ‖z-y‖

theorem slope_exists (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ L > (0:ℝ), UniformSlope f L := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd.continuous
  obtain ⟨A,hA⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) hd one_ne_zero
  refine ⟨max (max M (A:ℝ)) 1,zero_lt_one.trans_le (le_max_right _ _),
    (fun y => (hM y).trans ((le_max_left _ _).trans (le_max_left _ _))),?_⟩
  intro z y
  have hh := hA.dist_le_mul z y
  rw [dist_eq_norm,dist_eq_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))

theorem UniformSlope.remainder (h : UniformSlope f L) (hf : ContDiff ℝ 1 f) (x y : X) :
    |f (y-x) - f y + fderiv ℝ f y x| ≤ L*‖x‖^2 := by
  let g (z : X) := f z - fderiv ℝ f y z
  have hd (z : X) : HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f y) z :=
    (hf.differentiable one_ne_zero z).hasFDerivAt.sub (fderiv ℝ f y).hasFDerivAt
  have hp : 0 ≤ L := (norm_nonneg _).trans (h.1 y)
  have hb (z : X) (hz : z ∈ closedBall y ‖x‖) : ‖fderiv ℝ g z‖ ≤ L*‖x‖ := by
    rw [(hd z).fderiv]
    exact (h.2 _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hz) hp)
  have hs : y-x ∈ closedBall y ‖x‖ := by simp
  have hh := (convex_closedBall y ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hd z).differentiableAt) hb (mem_closedBall_self (norm_nonneg _)) hs
  have heq : g (y-x) - g y = f (y-x) - f y + fderiv ℝ f y x := by
    unfold g
    rw [map_sub]
    ring
  rw [heq,Real.norm_eq_abs,show y-x-y = -x by abel,norm_neg,mul_assoc,← pow_two] at hh
  exact hh

#print axioms UniformSlope.remainder

end NonLocalLib.Application.F5.ClassicalArea
