module

public import NonLocalLib.Application.P12BondLaw
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P12.Cohesion

/-!
# P12 · Time consistency of the one-step rules

Control the residual by a mean value estimate on the exact path.
For the trapezoidal rule the first derivative of that residual itself
has a second-order zero-step bound.
-/

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v a j : ℝ → E} {T s t M θ : ℝ}

def weighted (θ : ℝ) (x y : E) := (1-θ) • x + θ • y

def residual (θ : ℝ) (x v : ℝ → E) (s t : ℝ) :=
  x t - x s - (t-s) • weighted θ (v s) (v t)

private theorem subinterval (hs : 0 ≤ s) (ht : t ≤ T) : Icc s t ⊆ Icc 0 T :=
  Icc_subset_Icc hs ht

private theorem increment (hs : 0 ≤ s) (ht : t ≤ T) (hst : s ≤ t)
    (dx : ∀ r ∈ Icc 0 T, HasDerivWithinAt x (v r) (Icc 0 T) r)
    (bound : ∀ r ∈ Icc s t, ‖v r‖ ≤ M) :
    ‖x t - x s‖ ≤ M * (t-s) :=
  norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r hr => (dx r (subinterval hs ht hr)).mono (subinterval hs ht))
    (fun r hr => bound r (Ico_subset_Icc_self hr)) t (right_mem_Icc.mpr hst)

private theorem endpoint (hs : 0 ≤ s) (ht : t ≤ T) (hst : s ≤ t)
    (dx : ∀ r ∈ Icc 0 T, HasDerivWithinAt x (v r) (Icc 0 T) r)
    (dv : ∀ r ∈ Icc 0 T, HasDerivWithinAt v (a r) (Icc 0 T) r)
    (hm : 0 ≤ M) (bound : ∀ r ∈ Icc 0 T, ‖a r‖ ≤ M) (z : ℝ) (hz : z ∈ Icc s t) :
    ‖x t - x s - (t-s) • v z‖ ≤ M * (t-s)^2 := by
  let y (r : ℝ) := x r - r • v z
  have dy (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivWithinAt y (v r - v z) (Icc 0 T) r := by
    have e : HasDerivAt (fun q : ℝ => q • v z) (v z) r := by
      simpa using (hasDerivAt_id' r).smul_const (v z)
    exact (dx r hr).sub e.hasDerivWithinAt
  have h (r : ℝ) (hr : r ∈ Icc s t) : ‖v r - v z‖ ≤ M * (t-s) := by
    have h' := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q hq => (dv q (subinterval hs ht hq)).mono (subinterval hs ht))
      (fun q hq => bound q (subinterval hs ht hq)) hz hr
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hr.1,hz.2], by linarith only [hr.2,hz.1]⟩
  have e := increment hs ht hst dy h
  unfold y at e
  rw [sub_sub_sub_comm, ← sub_smul, mul_assoc, ← sq] at e
  exact e

theorem firstOrder (hs : 0 ≤ s) (ht : t ≤ T) (hst : s ≤ t)
    (dx : ∀ r ∈ Icc 0 T, HasDerivWithinAt x (v r) (Icc 0 T) r)
    (dv : ∀ r ∈ Icc 0 T, HasDerivWithinAt v (a r) (Icc 0 T) r)
    (hm : 0 ≤ M) (bound : ∀ r ∈ Icc 0 T, ‖a r‖ ≤ M) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖residual θ x v s t‖ ≤ M * (t-s)^2 := by
  have h := endpoint hs ht hst dx dv hm bound
  have e : residual θ x v s t = (1-θ) • (x t - x s - (t-s) • v s) +
      θ • (x t - x s - (t-s) • v t) := by
    unfold residual weighted
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (h s (left_mem_Icc.mpr hst)) (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left (h t (right_mem_Icc.mpr hst)) hθ.1)).trans_eq (by ring)

theorem trapezoid (hs : 0 ≤ s) (ht : t ≤ T) (hst : s ≤ t)
    (dx : ∀ r ∈ Icc 0 T, HasDerivWithinAt x (v r) (Icc 0 T) r)
    (dv : ∀ r ∈ Icc 0 T, HasDerivWithinAt v (a r) (Icc 0 T) r)
    (da : ∀ r ∈ Icc 0 T, HasDerivWithinAt a (j r) (Icc 0 T) r)
    (hm : 0 ≤ M) (bound : ∀ r ∈ Icc 0 T, ‖j r‖ ≤ M) :
    ‖residual (1/2) x v s t‖ ≤ M * (t-s)^3 := by
  let y := residual (1/2) x v s
  let z (r : ℝ) := (1/2:ℝ) • (v r - v s - (r-s) • a r)
  have dy (r : ℝ) (hr : r ∈ Icc 0 T) : HasDerivWithinAt y (z r) (Icc 0 T) r := by
    have d : HasDerivAt (fun q : ℝ => q-s) 1 r := (hasDerivAt_id' r).sub_const s
    have e : HasDerivWithinAt (fun q => weighted (1/2) (v s) (v q)) ((1/2:ℝ) • a r)
        (Icc 0 T) r := ((dv r hr).const_smul _).const_add _
    have de := ((dx r hr).sub_const (x s)).sub (d.hasDerivWithinAt.smul e)
    have eq : z r = v r - ((1:ℝ) • weighted (1/2) (v s) (v r) +
        (r-s) • ((1/2:ℝ) • a r)) := by
      unfold z weighted
      module
    rw [eq, add_comm]
    exact de
  have b (r : ℝ) (hr : r ∈ Icc s t) : ‖z r‖ ≤ M * (t-s)^2 := by
    have h := endpoint hs (hr.2.trans ht) hr.1 dv da hm bound r (right_mem_Icc.mpr hr.1)
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1/2:ℝ))]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1/2:ℝ) ≤ 1)).trans ?_
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hr.1) (sub_le_sub hr.2 le_rfl) 2) hm)
  have h := increment hs ht hst dy b
  have hs₀ : y s = 0 := by simp [y, residual]
  rw [hs₀, sub_zero, mul_assoc, ← pow_succ] at h
  exact h

end Time

end NonLocalLib.Application.P12.Cohesion

end
