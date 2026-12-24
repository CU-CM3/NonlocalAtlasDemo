module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# N12 · two-dimensional elastic coefficients for the interior stencil

The weights in (56)–(58) use an analytical volume. The final result
instead compares the two discretely normalized equations (103)–(104)
with the same classical coefficients, for arbitrary derivative data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N12.Weights

open Real

def influence (α h : ℝ) := 1 / h^α
def volume (α δ : ℝ) := 2 * π * δ^(4-α) / (4-α)
def axial (α δ h : ℝ) := volume α δ / (8 * influence α h * h^2)
def diagonal (α δ h : ℝ) := volume α δ / (16 * influence α (√2*h) * h^2)

variable {δ h α : ℝ}

theorem relation (hh : 0 < h) (α δ : ℝ) :
    axial α δ h = 2 ^ (1-α/2) * diagonal α δ h := by
  have he : (√2:ℝ)^α = (2:ℝ)^(α/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  unfold axial diagonal influence
  rw [Real.mul_rpow (Real.sqrt_nonneg _) hh.le, he,
    Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one]
  field_simp
  ring

theorem inverse_square (δ : ℝ) (hh : 0 < h) :
    axial 2 δ h = π*δ^2/8 ∧ diagonal 2 δ h = π*δ^2/8 := by
  have e := relation hh 2 δ
  norm_num at e
  rw [← e]
  have a : axial 2 δ h = π*δ^2/8 := by
    unfold axial influence volume
    norm_num
    field_simp
  exact ⟨a,a⟩

-- claim: N12-result-4@1
/-- Starting with the two moment weights and (58), the radial
power law gives a positive pair with the stated ratio for every
α below four. The eight entries coincide at α = 2 and δ = h. -/
theorem analytical_rule (hh : 0 < h) (hd : 0 < δ) (ha : α < 4) :
    0 < axial α δ h ∧ 0 < diagonal α δ h ∧
    axial α δ h = 2 ^ (1-α/2) * diagonal α δ h ∧
    (α = 2 → δ = h → axial α δ h = π*h^2/8 ∧ diagonal α δ h = π*h^2/8) := by
  have hv : 0 < volume α δ := by
    have h4 := sub_pos.mpr ha
    unfold volume
    positivity
  refine ⟨?_,?_,relation hh α δ,?_⟩
  · unfold axial influence
    positivity
  · unfold diagonal influence
    positivity
  · rintro rfl rfl
    exact inverse_square _ hh

/-- Both components have the same row after exchanging x and y.
The slots are the axial, transverse and mixed differences. -/
def discrete (K G U V a b c : ℝ) :=
  (K - 2*G)*(a+c) + G*((1+2*(U/(2*V)))*a + b + 2*c)
def classical (K G a b c : ℝ) := (K+G)*a + G*b + K*c

theorem row_match {K G U V : ℝ} (hg : 0 < G) (hv : 0 < V) :
    (∀ a b c, discrete K G U V a b c = classical K G a b c) ↔ U = 2*V := by
  constructor
  · intro eq
    have h := eq 1 0 0
    unfold discrete classical at h
    field_simp at h
    apply (mul_right_inj' hg.ne').mp
    linarith
  · rintro rfl a b c
    unfold discrete classical
    rw [div_self (by positivity)]
    ring

-- claim: N12-result-7@1
/-- In (103)–(104) write U = ω(h) A_L and V = ω(√2 h) A_D.
Equality for all derivative triples is equivalent to (54),
even after an arbitrary common positive scaling of these weights.
The constitutive reduction preceding (103) is an input here. -/
theorem normalized_match {G V z : ℝ} (hg : 0 < G) (hv : 0 < V) (hz : 0 < z)
    (K U : ℝ) :
    (∀ a b c, discrete K G (z*U) (z*V) a b c = classical K G a b c) ↔ U = 2*V := by
  rw [row_match hg (mul_pos hz hv),mul_left_comm 2 z V,mul_right_inj' hz.ne']

#print axioms analytical_rule
#print axioms normalized_match
end NonLocalLib.Application.N12.Weights
