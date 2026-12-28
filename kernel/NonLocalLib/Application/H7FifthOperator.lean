module

public import NonLocalLib.Application.H7FifthSymbol
public import NonLocalLib.Application.H9ContinueErrorCoeffs
import all NonLocalLib.Application.H9Generating
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Analyticity of the inverse generating operator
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
open NonLocalLib.Application.H9Generating (conv)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : E →ₗ[ℂ] E} {g x₀ : E} {Y : ℕ → E} {smooth : Bool}

variable [CompleteSpace E]

def continuousOperator (Q : Sectorial U K) (hK : 0 < K) : E →L[ℂ] E :=
  ⟨U,sectorial_continuous Q hK⟩

def generatingPencil (α τ : ℝ) (Q : Sectorial U K) (hK : 0 < K) (q : ℂ) : E →L[ℂ] E :=
  1 + l1Symbol α τ q • continuousOperator Q hK

def generatingInverse (α τ : ℝ) (Q : Sectorial U K) (hK : 0 < K) (q : ℂ) : E →L[ℂ] E :=
  Ring.inverse (generatingPencil α τ Q hK q)

theorem pencil_unit (A : Narrow K d θ) (g : Sector τ δ R θ)
    (ha : 0 < α) (ha' : α < 1) (Q : Sectorial U K) (hK : 0 < K)
    (hq : q ∈ sheet τ δ R θ) : IsUnit (generatingPencil α τ Q hK q) :=
  ContinuousLinearMap.isUnit_iff_bijective.mpr
    (pencil_bijective Q hK (sheet_wedge A g ha ha' hq))

theorem inverse_analytic (A : Narrow K d θ) (g : Sector τ δ R θ)
    (ha : 0 < α) (ha' : α < 1) (Q : Sectorial U K) (hK : 0 < K) :
    DifferentiableOn ℂ (generatingInverse α τ Q hK) (sheet τ δ R θ) := by
  have hh : DifferentiableOn ℂ (generatingPencil α τ Q hK) (sheet τ δ R θ) :=
    (differentiableOn_const 1).fun_add
      ((sheet_holomorphic A g ha ha').smul_const (continuousOperator Q hK))
  exact hh.inverse (fun _ hz => pencil_unit A g ha ha' Q hK hz)

theorem inverse_left (A : Narrow K d θ) (g : Sector τ δ R θ)
    (ha : 0 < α) (ha' : α < 1) (Q : Sectorial U K) (hK : 0 < K)
    (hq : q ∈ sheet τ δ R θ) (v : E) :
    generatingInverse α τ Q hK q (v + l1Symbol α τ q • U v) = v := by
  change (Ring.inverse (generatingPencil α τ Q hK q) * generatingPencil α τ Q hK q) v = v
  rw [Ring.inverse_mul_cancel _ (pencil_unit A g ha ha' Q hK hq)]
  rfl

theorem inverse_load (A : Narrow K d θ) (g : Sector τ δ R θ)
    (ha : 0 < α) (ha' : α < 1) (Q : Sectorial U K) (hK : 0 < K)
    (hq : q ∈ sheet τ δ R θ) (v : E) :
    generatingInverse α τ Q hK q v = resolve U v (l1Symbol α τ q) := by
  have h := inverse_left A g ha ha' Q hK hq (resolve U v (l1Symbol α τ q))
  rw [resolves Q hK v _ (sheet_wedge A g ha ha' hq)] at h
  exact h

#print axioms inverse_analytic
#print axioms inverse_load

end NonLocalLib.Application.H7.Fifth
