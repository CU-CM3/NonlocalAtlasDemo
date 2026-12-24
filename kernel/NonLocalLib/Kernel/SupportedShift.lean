module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A translation estimate for compactly supported fields

A displacement with n steps spanning a support diameter yields an
L² estimate by telescoping and an invariant integral. Integrating the
estimate against a calibrated displacement measure gives a uniform
nonlocal Poincaré bound. No lower pointwise bound on a density or
symmetry of the measure is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SupportedShift
open Set MeasureTheory Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : E → ℝ} {R D : ℝ} {z : E}

def Narrow (u : E → ℝ) (R : ℝ) :=
  ∀ x y, u x ≠ 0 → u y ≠ 0 → ‖y - x‖ < R

def edge (u : E → ℝ) (z x : E) := (u (x+z) - u x)^2

lemma march (hu : Narrow u R) (x z : E)
    (n : ℕ) (big : R ≤ n * ‖z‖) :
    (u x)^2 ≤ n * (∑ i ∈ Finset.range n, edge u z (x + i • z)) := by
  by_cases hx : u x = 0
  · rw [hx,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let f (i : ℕ) := u (x + i • z)
  have last : f n = 0 := by
    by_contra ne
    have bad := hu x (x+n • z) hx ne
    rw [add_sub_cancel_left,← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at bad
    exact not_lt.mpr big bad
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun _ => (1:ℝ)) (fun i => f (i+1) - f i)
  have start : f 0 = u x := by simp [f]
  have adj (i : ℕ) : (f (i+1) - f i)^2 = edge u z (x + i • z) := by
    simp only [f,edge,add_smul,one_smul,add_assoc]
  simp only [one_mul,Finset.sum_range_sub,last,start,zero_sub,neg_sq,
    one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,adj] at h
  exact h

variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddRightInvariant]

def massSq (ν : Measure E) (u : E → ℝ) := ∫ x, (u x)^2 ∂ν
def jumps (ν : Measure E) (u : E → ℝ) (z : E) := ∫ x, edge u z x ∂ν

theorem jump_control (hR : 0 ≤ R) (hu : Narrow u R)
    (i0 : Integrable (fun x => (u x)^2) ν)
    (ij : Integrable (edge u z) ν) (hz : ‖z‖ ≤ D) :
    ‖z‖^2 * massSq ν u ≤ (R+D)^2 * jumps ν u z := by
  have pos : 0 ≤ jumps ν u z := integral_nonneg fun _ => sq_nonneg _
  rcases (norm_nonneg z).eq_or_lt with h|h
  · rw [← h, zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
    exact mul_nonneg (sq_nonneg _) pos
  let n := ⌈R / ‖z‖⌉₊
  have big : R ≤ n * ‖z‖ := (div_le_iff₀ h).mp (Nat.le_ceil _)
  have upper : (n:ℝ) * ‖z‖ ≤ R+D := by
    have w : (n:ℝ) < R / ‖z‖ + 1 := Nat.ceil_lt_add_one (by positivity)
    have a := (lt_div_iff₀ h).mp (show (n:ℝ)-1 < R / ‖z‖ by linarith)
    linarith only [a,hz]
  let g (i : ℕ) (x : E) := edge u z (x + i • z)
  have it (i : ℕ) (_ : i ∈ Finset.range n) : Integrable (g i) ν :=
    ij.comp_add_right (i • z)
  have aux : massSq ν u ≤ (n:ℝ) * ((n:ℝ) * jumps ν u z) := by
    have w := integral_mono i0 ((integrable_finsetSum _ it).const_mul (n:ℝ))
      (fun x => march hu x z n big)
    rw [integral_const_mul,integral_finsetSum _ it] at w
    simpa only [massSq,jumps,g,integral_add_right_eq_self,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul] using w
  calc
    _ ≤ ‖z‖^2 * ((n:ℝ) * ((n:ℝ) * jumps ν u z)) :=
      mul_le_mul_of_nonneg_left aux (sq_nonneg _)
    _ = ((n:ℝ)*‖z‖)^2 * jumps ν u z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) upper 2) pos

theorem poincare {μ : Measure E} (hR : 0 ≤ R) (hu : Narrow u R)
    (support : ∀ᵐ z ∂μ, ‖z‖ ≤ D)
    (sq : Integrable (fun z => ‖z‖^2) μ)
    (i0 : Integrable (fun x => (u x)^2) ν)
    (ij : ∀ᵐ z ∂μ, Integrable (edge u z) ν)
    (int : Integrable (jumps ν u) μ) :
    (∫ z, ‖z‖^2 ∂μ) * massSq ν u ≤ (R+D)^2 * ∫ z, jumps ν u z ∂μ := by
  rw [← integral_mul_const,← integral_const_mul]
  refine integral_mono_ae (sq.mul_const _) (int.const_mul _) ?_
  filter_upwards [support,ij] with z hz hi
  exact jump_control ν hR hu i0 hi hz

#print axioms poincare
end NonLocalLib.Kernel.SupportedShift
