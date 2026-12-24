module

public import NonLocalLib.Application.N3EnergyBody
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The mixed Neumann source in displacement coordinates

Tao, Tian and Du (2017), pp. 289–292. We combine the two
load formulas using a prescribed left derivative a. The
affine addition is identically zero for a = 0, and then
no first-moment condition is needed. The unit second
moment controls the reflected term uniformly in x.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {δ a x s M : ℝ} {k : ℝ → ℝ≥0} {f : ℝ → ℝ}

def load (δ : ℝ) (k : ℝ → ℝ≥0) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (f x - ∫ y, reflected δ k f x y) + flux δ k a x

def forcing (a : ℝ) (f : ℝ → ℝ) (x s : ℝ) :=
  s^2*f x - correction f x s + HalfRow.jump (fun t => a*t) x s

theorem jump_affine (a x s : ℝ) :
    HalfRow.jump (fun t => a*t) x s = if s ≤ x then 0 else -a*s := by
  unfold HalfRow.jump
  split <;> ring

theorem correction_bound (bound : ∀ y, |f y| ≤ M) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    |correction f x s| ≤ M*s^2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (bound x)
  unfold correction
  split
  · rw [abs_zero];positivity
  next h =>
    have e : |(s-x)^2-x^2| ≤ s^2 := by
      rw [abs_le]
      constructor <;> nlinarith
    have b := (abs_add_le (f x) (f (s-x))).trans (add_le_add (bound x) (bound (s-x)))
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have r := mul_le_mul e b (abs_nonneg _) (sq_nonneg s)
    linarith [mul_nonneg hM (sq_nonneg s)]

theorem forcing_bound (a : ℝ) (bound : ∀ y, |f y| ≤ M)
    (hx : 0 ≤ x) (hs : 0 ≤ s) :
    |forcing a f x s| ≤ 2*M*s^2 + |a| * s := by
  have b : |s^2*f x| ≤ s^2*M := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (bound x) (sq_nonneg _)
  unfold forcing
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans ((add_le_add b (correction_bound bound hx hs)).trans_eq (by ring))) ?_)
  rw [jump_affine]
  split
  · rw [abs_zero];positivity
  rw [abs_mul,abs_neg,abs_of_nonneg hs]

theorem first_increments (p : Radial k δ) (h : MomentOne k) :
    Integrable (fun s => s) (increments k) := by
  have i : Integrable (fun s : ℝ => (k |s| : ℝ)*|s|) := h
  exact (p.transfer (g := fun s => s) (i.const_mul 2).integrableOn
    (fun s hs => by rw [abs_of_pos hs,mul_assoc])).1

theorem forcing_integrable (p : Radial k δ) (h : a = 0 ∨ MomentOne k) (M : ℝ) :
    Integrable (fun s => 2*M*s^2 + |a| * s) (increments k) := by
  have i := p.horizon.finite.const_mul (2*M)
  rcases h with rfl|h
  · simpa using i
  exact i.add ((first_increments p h).const_mul _)

theorem reflection_eq (p : Radial k δ) (hx : x ∈ J) (f : ℝ → ℝ) :
    (∫ s, correction f x s ∂increments k) = ∫ y, reflected δ k f x y := by
  rw [← reflect_integral hx.1.le, increments, integral_withDensity_eq_integral_smul p.density]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have e := coordinates p (fun _ => 0) f (Ioo_subset_Ico_self hx) hs
  have hz (y : ℝ) : spatial δ k (fun _ => 0) x y = 0 := by simp [spatial,indicator_apply]
  simpa only [HalfRow.jump,sub_self,ite_self,zero_add,hz,NNReal.smul_def,smul_eq_mul,
    NNReal.coe_mul,NNReal.coe_ofNat] using e

#print axioms reflection_eq

end NonLocalLib.Application.N3.Mixed
