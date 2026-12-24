module

public import NonLocalLib.Application.S12InterpolationChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Coercivity of the translated correlation on bounded sites

After a long enough translation the two stencils do not
intersect. Choosing the first integer strictly past this
distance yields a horizon-uniform estimate using the
physical diameter and a fixed mesh cap.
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

variable {κ : Type*} [Fintype κ]

variable {δ₀ : ℝ}

def diameterCap (R H₀ : ℝ) := 2*R + 2*H₀

def chainConstant (ι : Type*) [Fintype ι] (R H₀ δ₀ : ℝ) :=
  dim ι * (diameterCap R H₀ + δ₀)^2

theorem chain_nonneg (ι : Type*) [Fintype ι] (R H₀ δ₀ : ℝ) :
    0 ≤ chainConstant ι R H₀ δ₀ := mul_nonneg (dim_nonneg ι) (sq_nonneg _)

theorem correlation_far (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (X : κ → ι → ℤ) (bounded : ∀ j, ‖lattice h (X j)‖ ≤ R)
    (a : κ → ℝ) (s : ι → ℝ) (far : diameterCap R H₀ < ‖s‖) :
    correlation h X a s = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  have e : X k ∉ rectangle h (lattice h (X j)+s) := by
    intro he
    have b := neighbor_distance m le hp he
    have c := norm_sub_le (lattice h (X k)) (lattice h (X j))
    have g := norm_add_le (lattice h (X j)+s-lattice h (X k)) (lattice h (X k)-lattice h (X j))
    rw [sub_add_sub_cancel,add_sub_cancel_left] at g
    unfold diameterCap at far
    linarith only [b,c,g,bounded j,bounded k,far]
  exact mul_eq_zero_of_right _ (zero_outside m.pos e)

omit [DecidableEq ι] in
theorem length_upper (s : ι → ℝ) : lengthSq s ≤ dim ι*‖s‖^2 := by
  have p (i : ι) : s i^2 ≤ ‖s‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (coordinate_bound s i) _
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => p i)).trans_eq (by simp [dim])

theorem chain_floor (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀) (hr : 0 ≤ R)
    (X : κ → ι → ℤ) (inj : Injective X) (bounded : ∀ j, ‖lattice h (X j)‖ ≤ R)
    (a : κ → ℝ) (s : ι → ℝ) (hs : ‖s‖ ≤ δ₀) :
    (1/3:ℝ)^Fintype.card ι * (∑ j, (a j)^2) * lengthSq s ≤
      chainConstant ι R H₀ δ₀ * loss h X a s := by
  have hd := dim_nonneg ι
  have hL := loss_nonneg m X a s
  by_cases z : s = 0
  · rw [z,show lengthSq (0 : ι → ℝ) = 0 by simp [lengthSq],mul_zero]
    exact mul_nonneg (chain_nonneg _ _ _ _) (loss_nonneg m X a _)
  have pos := norm_pos_iff.mpr z
  let D := diameterCap R H₀
  have hD : 0 ≤ D := by unfold D diameterCap; positivity
  let n := ⌊D / ‖s‖⌋₊ + 1
  have low : D < (n:ℝ)*‖s‖ := by
    rw [← div_lt_iff₀ pos]
    simpa only [n,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (D/‖s‖)
  have high : (n:ℝ)*‖s‖ ≤ D + δ₀ := by
    have p := (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg hD pos.le))
    unfold n
    push_cast
    linarith only [p,hs]
  have e := correlation_far m le hp X bounded a (n • s) (by
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact low)
  have c := loss_chain m X a s n
  unfold loss at c
  rw [e,sub_zero] at c
  have low' := (correlation_zero m X inj a).trans c
  refine (mul_le_mul_of_nonneg_right low' (length_nonneg s)).trans ?_
  refine (mul_le_mul_of_nonneg_left (length_upper s) (mul_nonneg (sq_nonneg _) hL)).trans ?_
  rw [chainConstant,show (n:ℝ)^2*loss h X a s*(dim ι*‖s‖^2) =
      dim ι*((n:ℝ)*‖s‖)^2*loss h X a s by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) high 2) hd) hL

#print axioms chain_floor

end NonLocalLib.Application.S12.Interpolation
