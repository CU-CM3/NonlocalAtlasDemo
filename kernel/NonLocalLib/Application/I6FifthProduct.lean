module

public import NonLocalLib.Application.I6FifthInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Products of smooth fields and a Dirichlet cutoff cost
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

def product (p f : Field d) : Field d where
  u := p.u * f.u
  grad := p.u • f.grad + f.u • p.grad
  Hess x := (p.u x • f.Hess x + (innerSL ℝ (p.grad x)).smulRight (f.grad x)) +
    (f.u x • p.Hess x + (innerSL ℝ (f.grad x)).smulRight (p.grad x))
  first x := by
    change HasFDerivAt (p.u * f.u)
      (innerSL ℝ (p.u x • f.grad x + f.u x • p.grad x)) x
    rw [map_add,map_smul,map_smul]
    exact (p.first x).mul (f.first x)
  second x := ((p.first x).smul (f.second x)).add ((f.first x).smul (p.second x))
  smooth := by
    have hc (g r : Field d) :
        Continuous (fun x => g.u x • r.Hess x + (innerSL ℝ (g.grad x)).smulRight (r.grad x)) :=
      (g.cont.smul r.smooth).add (((StrongDual.smulRightL ℝ (Plane d) (Plane d)).continuous.comp
        ((innerSL ℝ).continuous.comp g.cgrad)).clm_apply r.cgrad)
    exact (hc p f).add (hc f p)

theorem product_support (p f : Field d) :
    tsupport (product p f).u ⊆ tsupport p.u := by
  apply closure_mono
  intro x hx hz
  exact hx (by simp [product,hz])

def mask (p : Field d) (δ : ℝ) (x : Plane d) :=
  (1-p.u x)^2 + δ^2 * ‖p.grad x‖^2

theorem mask_nn (p : Field d) (δ : ℝ) (x : Plane d) : 0 ≤ mask p δ x :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem product_error (p f : Field d) (δ : ℝ) (x : Plane d) :
    ‖f.u x - (product p f).u x‖^2 ≤ mask p δ x * ‖f.u x‖^2 := by
  change ‖f.u x - p.u x * f.u x‖^2 ≤ _
  rw [← one_sub_mul,Real.norm_eq_abs,sq_abs,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)

theorem product_cost (p f : Field d) (δ : ℝ) (x : Plane d) (hp : |p.u x| ≤ 1) :
    δ^2 * ‖(product p f).grad x‖^2 ≤
      2 * (δ^2 * ‖f.grad x‖^2 + mask p δ x * ‖f.u x‖^2) := by
  have h₁ : ‖p.u x • f.grad x‖ ≤ ‖f.grad x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hp
  have h₂ : ‖(product p f).grad x‖ ≤ ‖f.grad x‖ + ‖f.u x‖ * ‖p.grad x‖ := by
    apply (norm_add_le (p.u x • f.grad x) (f.u x • p.grad x)).trans
    rw [norm_smul (f.u x)]
    exact add_le_add h₁ le_rfl
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (sq_nonneg δ)).trans
  unfold mask
  nlinarith only [sq_nonneg (δ * (‖f.grad x‖-‖f.u x‖*‖p.grad x‖)),
    sq_nonneg ((1-p.u x)*‖f.u x‖)]

#print axioms product_cost

end NonLocalLib.Application.I6.Graded.Fifth
