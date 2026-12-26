module

public import NonLocalLib.Application.H7ContinueMeshRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · An exact Taylor identity along a quadratic time change
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

def quad (Q : Fin d → Fin d → ℝ) (v : Plane d) :=
  ∑ i, ∑ j, Q i j * (v i * v j)

def hsSquare (Q : Fin d → Fin d → ℝ) := ∑ i, ∑ j, (Q i j)^2

theorem hsSquare_nonneg (Q : Fin d → Fin d → ℝ) : 0 ≤ hsSquare Q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem quad_bound (Q : Fin d → Fin d → ℝ) (v : Plane d) :
    (quad Q v)^2 ≤ hsSquare Q * (‖v‖^2)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    ((Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset (Fin d)))
    (fun p => Q p.1 p.2) (fun p => v p.1 * v p.2)
  rw [Finset.sum_product,Finset.sum_product,Finset.sum_product] at h
  have he : (∑ i, ∑ j, (v i * v j)^2) = (‖v‖^2)^2 := by
    rw [EuclideanSpace.norm_sq_eq,sq]
    simp only [Real.norm_eq_abs,sq_abs,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  exact h.trans_eq (congrArg _ he)

/-- A scalar function with its first and second directional derivatives.
Only the restrictions along lines and continuity of the entries are used. -/
structure Jet (d : ℕ) where
  value : Plane d → ℝ
  grad : Plane d → Plane d
  second : Plane d → Fin d → Fin d → ℝ
  value_cont : Continuous value
  grad_cont : Continuous grad
  second_cont : ∀ i j, Continuous (fun x => second x i j)
  along : ∀ x v r, HasDerivAt (fun t : ℝ => value (x + t • v))
    ⟪grad (x + r • v),v⟫ r
  twice : ∀ x v r, HasDerivAt (fun t : ℝ => ⟪grad (x + t • v),v⟫)
    (quad (second (x + r • v)) v) r

theorem Jet.hs_cont (f : Jet d) : Continuous (fun x => hsSquare (f.second x)) :=
  continuous_finsetSum _ (fun i _ => continuous_finsetSum _ fun j _ =>
    (f.second_cont i j).pow 2)

theorem Jet.quad_cont (f : Jet d) (v : Plane d) :
    Continuous (fun x => quad (f.second x) v) :=
  continuous_finsetSum _ (fun i _ => continuous_finsetSum _ fun j _ =>
    (f.second_cont i j).mul continuous_const)

def Jet.residual (f : Jet d) (v x : Plane d) :=
  f.value v - f.value x - ⟪f.grad x,v-x⟫

theorem Jet.taylor (f : Jet d) (v x : Plane d) :
    f.residual v x =
      ∫ t in Icc (0:ℝ) 1, 2*t^3 * quad (f.second (radialPoint v x t)) (x-v) := by
  let u := x-v
  let g := fun t : ℝ =>
    t^2 * ⟪f.grad (v + t^2 • u),u⟫ - f.value (v + t^2 • u)
  let q := fun t : ℝ => 2*t^3 * quad (f.second (v + t^2 • u)) u
  have hd (t : ℝ) : HasDerivAt g (q t) t := by
    have ht := (hasDerivAt_id' t).pow 2
    have h₁ := (f.along v u (t^2)).comp t ht
    have h₂ := (f.twice v u (t^2)).comp t ht
    convert (ht.mul h₂).sub h₁ using 1
    · rfl
    unfold q
    simp only [Function.comp_apply,Nat.cast_ofNat,Pi.pow_apply]
    ring
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hi : Continuous q :=
    (show Continuous (fun t : ℝ => 2*t^3) by fun_prop).mul
      ((f.quad_cont u).comp (by fun_prop))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := g) (f' := q)
    zero_le_one hc.continuousOn (fun t _ => hd t) (hi.intervalIntegrable _ _)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  change f.residual v x = ∫ t in (0:ℝ)..1, q t
  rw [he,residual]
  simp only [g,u,one_pow,zero_pow (by decide : 2 ≠ 0),one_smul,zero_smul,add_zero,
    one_mul,zero_mul,show v+(x-v)=x by abel,
    show v-x=-(x-v) by abel,inner_neg_right]
  ring

#print axioms Jet.taylor

end NonLocalLib.Application.H7Continue
