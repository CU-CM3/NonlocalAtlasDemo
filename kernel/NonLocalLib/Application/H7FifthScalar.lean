module

public import NonLocalLib.Application.H7FifthInversion
public import NonLocalLib.Application.H7FifthSpectral
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The zero-operator contour and the normalization of the inverse transform
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}
open NonLocalLib.Application
open NonLocalLib.Application.H9Generating (conv)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : E →ₗ[ℂ] E} {g x₀ : E} {Y : ℕ → E} {smooth : Bool}

theorem zero_sectorial (K : ℝ) : Sectorial (0 : E →ₗ[ℂ] E) K := by
  intro f
  simp

theorem zero_resolve (v : E) (z : ℂ) : resolve (0 : E →ₗ[ℂ] E) v z = v := by
  have he : pencil (0 : E →ₗ[ℂ] E) z = LinearMap.id := by
    ext x
    rw [pencil_value,LinearMap.zero_apply,smul_zero,add_zero,LinearMap.id_apply]
  rw [resolve,he]
  exact Function.rightInverse_invFun (show Function.Surjective
    (LinearMap.id : E →ₗ[ℂ] E) from Function.surjective_id) v

def constantSymbol (v : E) (z : ℂ) : E := z⁻¹ • v

theorem zero_exact (v : E) (α : ℝ) :
    exactTime false α (0 : E →ₗ[ℂ] E) (resolve 0 v) = constantSymbol v := by
  funext z
  rw [exactTime,zero_resolve]
  rfl

theorem switched_rows (v : E) (α τ : ℝ) (n : ℕ) :
    DifferenceRows α τ n (0 : E →ₗ[ℂ] E) (timeTerm false 0 v) (fun j => switched j • v) := by
  intro j _
  simp [conv,timeTerm]

variable [CompleteSpace E]

theorem zero_discrete (A : Narrow K d θ) (a : Sector τ δ R θ)
    (ha : 0 < α) (ha' : α < 1) (hn : 0 < n) (v : E) :
    finiteContour ((n:ℝ)*τ) δ R θ
      (discreteTime false τ (spectrum α τ) (0 : E →ₗ[ℂ] E) (resolve 0 v)) = v := by
  rw [← difference_inversion A a ha ha' (zero_sectorial K) (switched_rows v α τ n),
    switched,ite_eq_right hn.ne',one_smul]

theorem zero_control (A : Narrow K d θ) (a : Sector τ t⁻¹ R θ)
    {D : ℝ} (hD : 1 ≤ D) (clk : ClockBound D)
    (ha : 0 < α) (ha' : α < 1) (hn : 0 < n) (he : (n:ℝ)*τ = t) (v : E) :
    ‖v - fullContour t t⁻¹ θ (constantSymbol v)‖ ≤
      H9Continue.contourCost θ 1 (timeCost K (budget D)*‖v‖)*τ*t^(-(1:ℝ)) := by
  have Q := zero_sectorial (E := E) K
  have p := canonical_spectral A a ha ha'
  have l := resolves Q (zero_lt_one.trans_le A.size) v
  have hh := (time_comparison A a ha.le ha'.le hD clk p Q l
    (finite_time A a p Q l false)
    (whole_time A (inv_pos.mp a.radius) ha.le ha'.le Q l false)).estimate a
  have hv := zero_discrete A a ha ha' hn v
  rw [he] at hv
  simpa only [hv,zero_exact,sigma,Bool.false_eq_true,↓reduceIte,sub_zero,pow_one] using hh

#print axioms zero_control

end NonLocalLib.Application.H7.Fifth
