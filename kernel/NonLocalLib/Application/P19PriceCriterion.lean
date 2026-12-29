module
public import NonLocalLib.Application.P19OuterLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalent criteria for interior slice recovery on convex domains
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Slicing
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit
open scoped ENNReal
open NonLocalLib.Application.P19

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {f J : ℝ → ℝ} {a b M K ε : ℝ} {δ : ℕ → ℝ}
variable {x : SliceField U (Body d)} {w : Body d → Body d}

variable (L : Material J f K a b) (hq : ‖q‖ = 1)
include L hq

theorem compare_windows
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : BoundedVersion x w M)
    (hi : closure U ⊆ O) :
    price hq U J a b w ≤ price hq O J a b w := by
  have h₁ := outer_lower L hq hU hU hb hd hdl hM hw (tendsto_const_nhds (x := x))
  rwa [(outer_limit L hq hU hb hO hB hd hdl hM hw hi).liminf_eq] at h₁

omit L hq in
theorem half_price {A B : ℝ≥0∞} (h : B ≤ A) (hl : (A+B)/2 ≤ B) : A = B := by
  by_cases hb : B = ∞
  · exact le_antisymm (le_top.trans_eq hb.symm) h
  rw [ENNReal.div_le_iff_le_mul (.inl (by norm_num)) (.inl (by simp)),mul_two] at hl
  exact le_antisymm ((ENNReal.add_le_add_iff_right hb).mp hl) h

-- claim: P19-t7-1@1
/-- A criterion at one target. Under the indicated convexity and
boundedness conditions, existence of any strong L² recovery at
the interior slice price is equivalent to equality with the larger
window price. No uniform bound is required on the approximants. -/
theorem recovery_iff
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : BoundedVersion x w M)
    (hi : closure U ⊆ O) (hc : Convex ℝ U) :
    (∃ y : ℕ → SliceField U (Body d), Tendsto y atTop (𝓝 x) ∧
      Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) J f (y n))) atTop
        (𝓝 (price hq U J a b w))) ↔
    price hq O J a b w = price hq U J a b w := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact half_price (compare_windows L hq hU hb hO hB hd hdl hM hw hi)
      ((lower_price L hq hU hb hO hB hd hdl hM hw hy).trans_eq h.liminf_eq)
  intro h
  refine ⟨fun _ => x,tendsto_const_nhds,?_⟩
  have h' := fixed_price L hq hU hb hO hB hd hdl hM hw hi hc
  rwa [centerPrice,h,← two_mul,ENNReal.div_eq_inv_mul,← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul] at h'

-- claim: P19-t6-5@1
/-- The fixed-field version of the price criterion. The two
integration domains in this equivalence are explicit. The equality
compares projected section energies, prior to a geometric formula
for the multidimensional jump measure. -/
theorem fixed_iff
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : BoundedVersion x w M)
    (hi : closure U ⊆ O) (hc : Convex ℝ U) :
    Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) J f x)) atTop (𝓝 (price hq U J a b w)) ↔
    price hq O J a b w = price hq U J a b w := by
  constructor
  · intro h
    exact (recovery_iff L hq hU hb hO hB hd hdl hM hw hi hc).mp ⟨fun _ => x,tendsto_const_nhds,h⟩
  intro h
  have h' := fixed_price L hq hU hb hO hB hd hdl hM hw hi hc
  rwa [centerPrice,h,← two_mul,ENNReal.div_eq_inv_mul,← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul] at h'

#print axioms compare_windows
#print axioms half_price
#print axioms recovery_iff
#print axioms fixed_iff

end NonLocalLib.Application.P19Slicing
