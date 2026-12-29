module
public import NonLocalLib.Kernel.LayerChords
public import NonLocalLib.Kernel.ConvexLayer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling a convex obstacle about an interior ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open scoped Pointwise
open Module NonLocalLib.Kernel.Slicing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U D G : Set E} {x y : E} {s r B : ℝ}

theorem power_layer (n : ℕ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    (1+s)^n - 1 ≤ (2^n-1)*s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+s by linarith)
    have h' := mul_le_mul_of_nonneg_left (show 1+s ≤ 2 by linarith)
      (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))) hs)
    rw [pow_succ,pow_succ]
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem outside_combo (hc : Convex ℝ D) (hx : closedBall x r ⊆ D)
    (hs : 0 < s) (hy : y ∈ D) :
    closedBall y (s*r) ⊆ (-s • x) +ᵥ ((1+s) • D) := by
  intro z hz
  have h : 0 < 1+s := by linarith
  let u := x + s⁻¹ • (z-y)
  have hu : u ∈ closedBall x r := by
    unfold u
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs]
    simpa only [mem_closedBall,dist_eq_norm] using hz
  have hw := hc (hx hu) hy (div_pos hs h).le (div_pos zero_lt_one h).le
    (by rw [← add_div,add_comm s,div_self h.ne'])
  refine ⟨_,⟨_,hw,rfl⟩,?_⟩
  dsimp only
  rw [vadd_eq_add,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',
    mul_div_cancel₀ _ h.ne',one_smul]
  unfold u
  rw [smul_add,smul_inv_smul₀ hs.ne',neg_smul]
  abel

#print axioms power_layer
#print axioms outside_combo

end NonLocalLib.Kernel.SliceLimit
