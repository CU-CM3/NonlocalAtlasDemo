module

public import NonLocalLib.Application.H9ContinueErrorCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Estimates for each scalar starting correction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {F : ℂ → ℂ} {a c : ℕ → ℂ}

def correctedConstant (k : ℕ) (a : ℕ → ℂ) (z : ℂ) := z/(1-z) + correction k a z

def subMoment (k j : ℕ) (b : ℕ → ℂ) (z : ℂ) :=
  moment j z / (j.factorial:ℂ) + correction k b z

def waveMoment (k j : ℕ) (b : ℕ → ℂ) (z : ℂ) :=
  bdf k z * moment j z / (j.factorial:ℂ) + correction k b z

def velocityMoment (k : ℕ) (c : ℕ → ℂ) (z : ℂ) := moment 1 z + correction k c z

theorem correction_continuous (k : ℕ) (a : ℕ → ℂ) :
    ContinuousOn (correction k a) {(1:ℂ)}ᶜ := (prefix_entire _ _ _).continuousOn

theorem constant_continuous (k : ℕ) (a : ℕ → ℂ) :
    ContinuousOn (correctedConstant k a) {(1:ℂ)}ᶜ :=
  (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    fun _ h => sub_ne_zero.mpr (Ne.symm h)).add (correction_continuous _ _)

theorem subMoment_continuous (k j : ℕ) (b : ℕ → ℂ) :
    ContinuousOn (subMoment k j b) {(1:ℂ)}ᶜ :=
  ((moment_differentiable j).continuousOn.div_const _).add (correction_continuous _ _)

theorem waveMoment_continuous (k j : ℕ) (b : ℕ → ℂ) :
    ContinuousOn (waveMoment k j b) {(1:ℂ)}ᶜ :=
  (((bdf_continuous k).continuousOn.mul (moment_differentiable j).continuousOn).div_const
    _).add (correction_continuous _ _)

theorem velocityMoment_continuous (k : ℕ) (c : ℕ → ℂ) :
    ContinuousOn (velocityMoment k c) {(1:ℂ)}ᶜ :=
  ((moment_differentiable 1).continuousOn.add (correction_continuous _ _))

theorem corrected_defect (k : ℕ) (a : ℕ → ℂ) :
    defect k 1 (correctedConstant k a) = fun z => mu k a z - 1 := by
  funext z
  simp [defect,correctedConstant,mu]

theorem scalar_identity (hn : normal k r φ ≠ 0) (m : ℕ) (F : ℂ → ℂ) :
    (r:ℂ)^m*F (exp (-point r φ)) - ((direction φ)⁻¹)^m =
      ((normal k r φ)⁻¹)^m*defect k m F (exp (-point r φ)) +
      (((normal k r φ)⁻¹)^m - ((direction φ)⁻¹)^m) := by
  have he : bdf k (exp (-point r φ)) = (r:ℂ)*normal k r φ := (normal_eq k r φ).symm
  rw [defect,he,mul_pow,mul_sub,mul_one,← mul_assoc,← mul_assoc,
    mul_right_comm (((normal k r φ)⁻¹)^m) ((r:ℂ)^m) ((normal k r φ)^m),
    ← mul_pow,inv_mul_cancel₀ hn,one_pow]
  ring

theorem scalar_order (a : Stable k α cfl β θ) (hd : ContinuousOn F {(1:ℂ)}ᶜ)
    (h : atOne k (defect k m F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r φ : ℝ, 0 < r → (r,φ) ∈ region θ →
      ‖(r:ℂ)^m*F (exp (-point r φ)) - ((direction φ)⁻¹)^m‖ ≤ C * r^k := by
  obtain ⟨C,hC,h₁⟩ := atOne.scaled a h (defect_continuous k m hd)
  obtain ⟨L,hL,h₂⟩ := values_bounds a (reciprocal_diff m).continuousOn
  obtain ⟨B,hB,h₃⟩ := order_transfer a (reciprocal_diff m)
  refine ⟨L*C+B,by positivity,fun r φ hr hp => ?_⟩
  have hv : normal k r φ ∈ values k θ := .inl ⟨(r,φ),hp,rfl⟩
  rw [scalar_identity (slitPlane_ne_zero (a.normal_slit hp)),add_mul,mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h₃ _ _ hp))
  rw [Complex.norm_mul]
  exact mul_le_mul (h₂ _ hv) (h₁ _ _ hr hp) (norm_nonneg _) hL.le

#print axioms scalar_order

end NonLocalLib.Application.H9Continue
