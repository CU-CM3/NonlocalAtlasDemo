module

public import NonLocalLib.Application.P2OrdinaryDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · The ordinary elastic law factors through the lengths

Silling et al., J. Elasticity 88 (2007), pp. 168–169, Proposition 11.1
and Corollary 11.1. The state product (11) gives the L² norm and the
Fréchet derivative in (23). Noncollapse is (38), modulo null sets.
No regularity in the reference bond or uniform separation from zero
is imposed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Ordinary
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

open Direction

variable {W : V μ → ℝ} {τ : V μ → S μ}

theorem Law.mobile (law : Law W τ) {Y Z : V μ} (hY : free Y) (hZ : free Z)
    (eq : lengths Y = lengths Z) : τ Y = τ Z := by
  have h := law.scalar_deriv Y hY
  rw [eq] at h
  have he := h.unique (law.scalar_deriv Z hZ)
  exact ext_inner_right ℝ fun z => DFunLike.congr_fun he z

theorem Law.objective (law : Law W τ) {Y Z : V μ} (hY : free Y)
    (Q : Vec3 ≃ₗᵢ[ℝ] Vec3) (he : ∀ᵐ x ∂μ, Z x = Q (Y x)) :
    free Z ∧ W Z = W Y ∧ τ Z = τ Y ∧
    ∀ᵐ x ∂μ, τ Z x • (‖Z x‖⁻¹ • Z x) = Q (τ Y x • (‖Y x‖⁻¹ • Y x)) := by
  have hZ : free Z := by
    filter_upwards [he,hY] with x hx hy
    simp [hx,hy]
  have eq : lengths Z = lengths Y := by
    apply Lp.ext
    filter_upwards [he,lengths_ae Z,lengths_ae Y] with x hx hz hy
    rw [hz,hy,hx,Q.norm_map]
  have hm := law.mobile hZ hY eq
  refine ⟨hZ,?_,hm,?_⟩
  · rw [law.factor Z hZ,law.factor Y hY,eq]
  · filter_upwards [he] with x hx
    rw [hm,hx,Q.norm_map,map_smul,map_smul]

-- claim: P2-result-5@1
/-- A length functional gives both the stored energy and the scalar
force. Equal lengths imply equal scalar forces. A common rigid rotation
preserves energy and rotates the vector force at almost every bond. -/
theorem length_law (law : Law W τ) :
    ∃ w : S μ → ℝ, ∀ Y, free Y →
      W Y = w (lengths Y) ∧
      HasFDerivAt w (innerSL ℝ (τ Y)) (lengths Y) ∧
      (∀ Z, free Z → lengths Y = lengths Z → τ Y = τ Z) ∧
      ∀ (Q : Vec3 ≃ₗᵢ[ℝ] Vec3) (Z : V μ), (∀ᵐ x ∂μ, Z x = Q (Y x)) →
        free Z ∧ W Z = W Y ∧ τ Z = τ Y ∧
        ∀ᵐ x ∂μ, τ Z x • (‖Z x‖⁻¹ • Z x) = Q (τ Y x • (‖Y x‖⁻¹ • Y x)) := by
  exact ⟨scalarEnergy W,fun Y h => ⟨law.factor Y h,law.scalar_deriv Y h,
    fun _ hh => law.mobile h hh,fun Q _ => law.objective h Q⟩⟩

#print axioms length_law

end NonLocalLib.Application.P2.Ordinary
