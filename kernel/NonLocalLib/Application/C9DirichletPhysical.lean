module

public import NonLocalLib.Application.C9DirichletFar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identification with the gradient of the physical potential
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {Ω : Set (Space n)}


theorem Admits.action [NeZero n] (hs : 0 < s) (hl : s < 1)
    {U : Field n} (hp : Admits s U)
    (hd : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (j : Fin n) :
    Integrable (fun x => potential s U x * fderiv ℝ v x (C9.axis j)) ∧
    fractionalAction s U (C9.axis j) v = -(∫ x, U x * partialRiesz s v j x) := by
  obtain ⟨d,k⟩ := ordinarySmooth hd hk (C9.axis j)
  let ψ := ordinary v (C9.axis j)
  have hw := hp.weighted_int hs hl d.continuous k
  have he (y : X) : potential s U y * fderiv ℝ v y (C9.axis j) =
      factor n s * ∫ x, weighted s ψ U x y := by
    rw [potential_eq hs,measurePotential]
    simp only [weighted,smul_eq_mul,integral_const_mul,ψ,ordinary]
    ring
  refine ⟨(hw.integral_prod_right.const_mul _).congr (Eventually.of_forall fun y => (he y).symm),?_⟩
  unfold fractionalAction
  simp_rw [he]
  rw [integral_const_mul,← integral_integral_swap hw,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [partialRiesz,potentialSmooth hs hl hd hk,← integral_add_left_eq_self (weighted s ψ U x) x]
  simp only [weighted,ψ,smul_eq_mul,add_sub_cancel_left,← mul_assoc,integral_mul_const]
  rw [show (fun z => ordinary v (C9.axis j) (x+z) * C10.Inversion.riesz s z) =
    fun z => C10.Inversion.riesz s z * ordinary v (C9.axis j) (x+z) from funext fun _ => mul_comm _ _]
  ring

theorem Gradient.physical [NeZero n] (hs : 0 < s) (hl : s < 1)
    {U : Field n} {V : VectorField n} (hg : Gradient s U V)
    (hp : Admits s U) : Physical s U V := by
  intro v hd hk j
  obtain ⟨hi,he⟩ := hp.action hs hl hd hk j
  refine ⟨hi,?_,he.trans (hg.test hs hl hd hk j).symm⟩
  have hv : MemLp v 2 volume := hd.continuous.memLp_of_hasCompactSupport hk
  apply ((Lp.memLp (get j V)).integrable_mul hv).congr
  filter_upwards [get_ae j V] with x hx
  rw [Pi.mul_apply,hx]

#print axioms Gradient.physical

end NonLocalLib.Application.C9.Dirichlet
