module

public import NonLocalLib.Application.E7FifthFrontMaximum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Upper tangent at and across the front

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–25.
The square of the positive part admits a quadratic upper tangent
even when the signed distance is zero. Apply the same tangent in
time and every spatial direction.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}
    {v g p h w H ρ σ ℓ m : ℝ} {G : E → ℝ}

theorem tangent (p z : ℝ) : (max (p+z) 0)^2 ≤ (max p 0+z)^2 := by
  rcases le_total (p+z) 0 with h|h
  · rw [max_eq_right h]
    simpa using sq_nonneg (max p 0+z)
  rw [max_eq_left h]
  exact pow_le_pow_left₀ h (add_le_add_left (le_max_left p 0) _) 2

theorem front_time (hL : 0 < L) (ht : 0 < t)
    (heq : U t x = parabola L ρ b C e t x + (pad ρ η x+m)*exp (D*t))
    (hup : ∀ s ∈ Icc 0 t, U s x ≤ parabola L ρ b C e s x + (pad ρ η x+m)*exp (D*s))
    (hder : HasDerivAt (fun s => U s x) v t) :
    2*L*(ray ρ b C e t x)*ρ*C + D*((pad ρ η x+m)*exp (D*t)) ≤ v := by
  let h := ray ρ b C e t x
  have hp (s : ℝ) : parabola L ρ b C e s x ≤ L*(h+(ρ*C)*(s-t))^2 := by
    apply mul_le_mul_of_nonneg_left _ hL.le
    unfold h ray
    rw [show ρ*(b+C*s-⟪e,x⟫) = ρ*(b+C*t-⟪e,x⟫)+(ρ*C)*(s-t) by ring]
    exact tangent _ _
  have hd₁ := ((((((hasDerivAt_id' t).sub_const t).const_mul (ρ*C)).const_add h).pow 2).const_mul L)
  have hd₂ := (((hasDerivAt_id' t).const_mul D).exp).const_mul (pad ρ η x+m)
  have hd := left_derivative ht (hder.sub (hd₁.add hd₂)) (by
    intro s hs
    simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,heq,sub_self,mul_zero,add_zero]
    have hh : parabola L ρ b C e t x = L*h^2 := rfl
    rw [hh,sub_self]
    exact sub_nonpos.mpr ((hup s hs).trans (add_le_add_left (hp s) _)))
  norm_num at hd
  unfold h at hd
  linarith only [hd]

theorem front_gradient {q : E → ℝ} (hg : Gradient u x G)
    (hq : ∀ y t, q ((t:ℝ) • y) = t*q y)
    (hu : ∀ y, u (x+y) - u x ≤ q y + d*‖y‖^2) : G = q := by
  funext y
  let C := d*‖y‖^2
  let f := fun t : ℝ => (u (x+t • y)-u x)-(t*q y + t^2*C)
  have hx : IsLocalMax f 0 := by
    have hz : f 0 = 0 := by simp [f]
    apply Eventually.of_forall
    intro t
    rw [hz]
    apply sub_nonpos.mpr
    have h := hu (t • y)
    rw [hq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    unfold C
    linarith only [h]
  have hd := ((hg y).sub_const (u x)).sub
    (((hasDerivAt_id' (0:ℝ)).mul_const (q y)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const C))
  have hz := hx.hasDerivAt_eq_zero hd
  norm_num at hz
  linarith only [hz]

#print axioms front_time
#print axioms front_gradient

end NonLocalLib.Application.E7Fifth
