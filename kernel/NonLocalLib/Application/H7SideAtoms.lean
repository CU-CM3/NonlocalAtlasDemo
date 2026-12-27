module

public import NonLocalLib.Application.H7SideRelaxation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compare the two reciprocal impedances before averaging
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {x ζ z w : ℂ} {C D K r t τ d s α : ℝ}
variable {j : ℝ}

structure Strip (x : ℂ) (d j : ℝ) : Prop where
  sign : |j| = 1
  direction : Cone (d/2) j x
  imag : |x.im| ≤ π
  size : ‖x‖ ≤ 3*π/2
  nonzero : x ≠ 0

namespace Strip

theorem angles (h : Strip x d j) (hd : 0 ≤ d) (hs : 0 < s) :
    Cone d j (memory x s) ∧ Cone d j (sampled x s) := by
  have p := (h.direction.shrink hd).inv.move (inv_pos.mpr hs).le
  have u := (tick_cone h.direction h.sign hd h.imag (tick_ne h.nonzero h.size)).move
    (relax_pos hs).le
  simpa [memory,sampled] using And.intro p.inv u.inv

theorem difference (h : Strip x d j) (hd : 0 ≤ d) (hs : 0 < s) :
    sampled x s - memory x s =
      (x⁻¹ + ((s⁻¹ : ℝ):ℂ) - ((tick x)⁻¹+1+(relax s:ℂ))) * memory x s * sampled x s := by
  have p := (h.direction.shrink hd).inv.nz (inv_pos.mpr hs)
  have u := (tick_cone h.direction h.sign hd h.imag (tick_ne h.nonzero h.size)).nz
    (relax_pos hs)
  have key {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
      b⁻¹-a⁻¹ = (a-b)*a⁻¹*b⁻¹ := by field_simp
  exact key p u

theorem point (h : Strip x d j) (hd : 0 ≤ d) (hd' : d ≤ 1) (hs : 0 < s)
    (hD : 1 ≤ D) (clk : ClockBound D) :
    ‖sampled x s - memory x s‖ ≤ (D+1)*3*‖x‖*‖sampled x s‖ := by
  have hn := h.direction.shrink hd
  have m := hn.magnitude h.sign hd hd' hs h.nonzero
  have q : ‖x⁻¹+((s⁻¹:ℝ):ℂ) - ((tick x)⁻¹+1+(relax s:ℂ))‖ ≤ D+1 := by
    rw [norm_sub_rev,show (tick x)⁻¹+1+(relax s:ℂ)-(x⁻¹+((s⁻¹:ℝ):ℂ)) =
      ((tick x)⁻¹-x⁻¹) + ((1+relax s-s⁻¹:ℝ):ℂ) by push_cast;ring]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (clk x h.nonzero h.size).1 (relax_error hs)
  rw [h.difference hd hs,norm_mul,norm_mul,mul_assoc (D+1)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul q m (norm_nonneg _) (by linarith)) (norm_nonneg _)

end Strip

end NonLocalLib.Application.H7.OneSided
