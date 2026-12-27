module

public import NonLocalLib.Application.N16JacobiMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first and second directional identities at a unit vector
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel Module

variable {s t a b c d w p q r R δ ε : ℝ} {i j k m n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {x y z u v : E}

local notation "S" => sphere (0 : E) 1
local notation "σ" => Measure.toSphere (volume : Measure E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem norm_diff (x v : E) : HasDerivAt (fun t : ℝ => ‖x+t • v‖^2) (2*⟪x,v⟫) 0 := by
  simp only [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const ⟪x,v⟫).const_mul 2).const_add (‖x‖^2)
  simpa using! h.add ((hasDerivAt_pow 2 (0:ℝ)).mul_const (‖v‖^2))

theorem first_mixed (i : ℕ) (hu : ‖u‖ = 1) (x v : E) :
    mixed (2*i+1) 1 x v = moment (i+1) u * (‖x‖^2)^i * ⟪x,v⟫ := by
  have he : ∀ t : ℝ, mixed (2*i+1+1) 0 (x+t • v) v =
      moment (i+1) u * (‖x+t • v‖^2)^(i+1) := by
    intro t
    rw [← moment_power _ hu]
    simp [mixed,moment,show 2*(i+1)=2*i+1+1 by omega]
  have h₁ := mixed_deriv (2*i+1) 0 x v 0
  simp_rw [he] at h₁
  have h₂ := ((norm_diff x v).pow (i+1)).const_mul (moment (i+1) u)
  have h := h₁.unique h₂
  simp only [zero_smul,add_zero,Nat.add_sub_cancel,zero_add,Nat.cast_succ,Nat.cast_mul,
    Nat.cast_zero] at h
  apply (mul_left_cancel₀ (show (2:ℝ)*i+1+1 ≠ 0 by positivity))
  linarith only [h]

theorem second_mixed (i : ℕ) (hu : ‖u‖ = 1) (v : E) :
    (2*(i:ℝ)+1) * mixed (2*i) 2 u v =
      moment (i+1) u * (2*i*⟪u,v⟫^2+‖v‖^2) := by
  have h₁ := mixed_deriv (2*i) 1 u v 0
  simp_rw [first_mixed i hu] at h₁
  have he : HasDerivAt (fun t : ℝ => ⟪u+t • v,v⟫) (‖v‖^2) 0 := by
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (‖v‖^2)).const_add ⟪u,v⟫)
  have h₂ := (((norm_diff u v).pow i).const_mul (moment (i+1) u)).mul he
  have h := h₁.unique h₂
  simp only [Pi.pow_apply,zero_smul,add_zero,hu,one_pow,show (1:ℕ)+1=2 from rfl,Nat.cast_mul,Nat.cast_ofNat] at h
  linarith only [h]

end NonLocalLib.Application.N16.Jacobi
