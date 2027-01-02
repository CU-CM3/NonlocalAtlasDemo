module

public import NonLocalLib.Kernel.PhasePointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact energy of the difference under the bond operator

The polarization identity is needed for integrated stability. Finiteness
of the two individual energies and the defining tests suffice. No
assumption is made about the integrability of the bare kernel.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ViscousPhase

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase DissipativePrimitive

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def Energy (K : X → X → ℝ) (u : H μ) := Integrable (increments K u u) (μ.prod μ)

structure Bonds (K : X → X → ℝ) (u b : H μ) : Prop where
  energy : Energy K u
  value : Action K u b
  dual : ∀ v, Energy K v → Integrable (increments K u v) (μ.prod μ) ∧ ⟪b,v⟫ = form K u v

def MonotoneLaw (B : H μ → H μ → Prop) : Prop :=
  ∀ ⦃u v b e⦄, B u b → B v e → 0 ≤ ⟪b-e,u-v⟫

variable {K : X → X → ℝ}

theorem Bonds.gap {u v b e : H μ} (hb : Bonds K u b) (he : Bonds K v e) :
    Energy K (u-v) ∧ ⟪b-e,u-v⟫ = form K (u-v) (u-v) := by
  obtain ⟨h₁,e₁⟩ := hb.dual u hb.energy
  obtain ⟨h₂,e₂⟩ := hb.dual v he.energy
  obtain ⟨h₃,e₃⟩ := he.dual u hb.energy
  obtain ⟨h₄,e₄⟩ := he.dual v he.energy
  have h : (fun z => (increments K u u z - increments K u v z) -
      (increments K v u z - increments K v v z)) =ᵐ[μ.prod μ] increments K (u-v) (u-v) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub u v),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_sub u v)] with z hx hy
    simp only [increments,hx,hy,Pi.sub_apply]
    ring
  refine ⟨((h₁.sub' h₂).sub' (h₃.sub' h₄)).congr h,?_⟩
  rw [inner_sub_left,inner_sub_right,inner_sub_right,e₁,e₂,e₃,e₄]
  unfold form
  rw [integral_congr_ae h.symm,integral_sub (h₁.sub' h₂) (h₃.sub' h₄),
    integral_sub h₁ h₂,integral_sub h₃ h₄]

theorem form_pos (hk : ∀ x y, 0 ≤ K x y) (u : H μ) : 0 ≤ form K u u := by
  apply integral_nonneg
  intro z
  simp only [Pi.zero_apply,increments,mul_assoc]
  exact div_nonneg (mul_nonneg (hk _ _) (mul_self_nonneg _)) (by norm_num)

end NonLocalLib.Kernel.ViscousPhase
