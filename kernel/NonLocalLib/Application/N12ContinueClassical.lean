module

public import NonLocalLib.Application.N12ContinueHorizon
public import NonLocalLib.Application.N12ContinueCells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N12 · Which weights recover the classical coefficients?

Seleson, Du and Parks, SAND2016-7606J (25 July 2016), §§3.1 and 4.1.
We separate exact one-dimensional stencil equality from the two-dimensional
coefficient comparison in (44)–(52). These are interior comparisons for
smooth data. They do not estimate an error near a crack.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N12.Comparison

open Real

def line (h δ K α V : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  K / normalizer δ α * ((u (x+h)-2*u x+u (x-h)) / h^α) * V

def selected (h δ α : ℝ) := (δ/h)^(3-α) * h/(3-α)

theorem exact_line {h δ α : ℝ} (hh : 0 < h) (hd : 0 < δ) (ha : α < 3)
    (K : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    line h δ K α (selected h δ α) u x = K * (u (x+h)-2*u x+u (x-h))/h^2 := by
  have e : 0 < 3-α := by linarith
  rw [line,selected,normalizerEq ha,Real.div_rpow hd.le hh.le,Real.rpow_sub hh 3 α]
  norm_num
  field_simp

theorem ordinary {h : ℝ} (hh : 0 < h) (x : ℝ) :
    line h h 1 0 h (fun y => y^2) x = 6 ∧
    line h h 1 0 (selected h h 0) (fun y => y^2) x = 2 := by
  constructor
  · rw [line, normalizerEq (by norm_num : (0:ℝ)<3)]
    norm_num
    field_simp
    ring
  · rw [exact_line hh hh (by norm_num)]
    field_simp
    ring

def expression (A B K G x y z : ℝ) :=
  (A+B)^2 * K * (x+z) + 2*(2*A-(A+B)^2)*G*x + 2*B*G*(x+y) + 2*(2*B-(A+B)^2)*G*z

def both (α δ h L D : ℝ) : Prop :=
  let A := 4*h^2/Horizon.moment α δ * Weights.influence α h * L
  let B := 4*h^2/Horizon.moment α δ * (2*Weights.influence α (√2*h)) * D
  ∀ (K G : ℝ) (xx yy xy : ℝ × ℝ),
    expression A B K G xx.1 yy.1 xy.2 = Weights.classical K G xx.1 yy.1 xy.2 ∧
    expression A B K G yy.2 xx.2 xy.1 = Weights.classical K G yy.2 xx.2 xy.1

theorem expression_exact {A B : ℝ} (h : A+B = 1 ∧ 2*B = 1 ∧
    2*A-(A+B)^2 = 0 ∧ 2*B-(A+B)^2 = 0) (K G x y z : ℝ) :
    expression A B K G x y z = Weights.classical K G x y z := by
  rw [expression, h.2.2.1, h.2.2.2, h.1, h.2.1, Weights.classical]
  ring

theorem planar {h δ α : ℝ} (hh : 0 < h) (hd : 0 < δ) (ha : α < 4) :
    both α δ h (Horizon.axial α δ h) (Horizon.diagonal α δ h) := by
  have eq := (Horizon.conditions_iff hh hd ha _ _).mpr ⟨rfl,rfl⟩
  exact fun _ _ _ _ _ => ⟨expression_exact eq _ _ _ _ _, expression_exact eq _ _ _ _ _⟩

-- claim: N12-result-1@2
/-- A quantitative version of the comparison in the introduction. For
every mesh size the standard full cell and the selected weight give
different answers on a smooth quadratic. Equation (11) exactly recovers
the centered row for every displacement. Equations (56)–(57) recover
both classical coefficient rows in two dimensions. -/
theorem recover_classical {h δ : ℝ} (hh : 0 < h) (hd : 0 < δ) :
    (∀ x, line h h 1 0 h (fun y => y^2) x = 6 ∧
      line h h 1 0 (selected h h 0) (fun y => y^2) x = 2) ∧
    (∀ α : ℝ, α < 3 → ∀ (K : ℝ) (u : ℝ → ℝ) (x : ℝ),
      line h δ K α (selected h δ α) u x = K * (u (x+h)-2*u x+u (x-h))/h^2) ∧
    (∀ α : ℝ, α < 4 → both α δ h (Horizon.axial α δ h) (Horizon.diagonal α δ h)) :=
  ⟨ordinary hh, fun _ ha => exact_line hh hd ha, fun _ ha => planar hh hd ha⟩

#print axioms recover_classical

end NonLocalLib.Application.N12.Comparison
