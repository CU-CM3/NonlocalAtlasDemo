module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Kernel.SequenceSpan
public import NonLocalLib.Kernel.ProfileCompact
public import NonLocalLib.Kernel.ProfileRayleigh
public import NonLocalLib.Kernel.ProfileEmpty
public import NonLocalLib.Kernel.ProfileModulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Simplicity from improvement of positivity
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {v w : Lp ℝ 2 μ} {b : ℝ}
open RayleighFlow

variable {r : ℝ}

theorem Positive.nonneg (hv : Positive v) : 0 ≤ v :=
  (Lp.coeFn_nonneg _).mp (hv.mono fun _ hx => hx.le)

theorem Upper.one_sign (h : Upper A r) (hs : Symmetric A) (hm : Monotone A)
    (hi : Improves A) (hv : A v = r • v) : 0 ≤ v ∨ v ≤ 0 := by
  have he := h.modulus hs hm hv
  have h₁ : 0 ≤ |v|-v := sub_nonneg.mpr (le_abs_self _)
  have h₂ : 0 ≤ |v|+v := neg_le_iff_add_nonneg.mp (neg_le_abs v)
  by_cases h₃ : |v|-v = 0
  · exact Or.inl ((sub_eq_zero.mp h₃) ▸ abs_nonneg v)
  by_cases h₄ : |v|+v = 0
  · have ha : |v| = -v := eq_neg_of_add_eq_zero_left h₄
    exact Or.inr (neg_nonneg.mp (ha ▸ (abs_nonneg v)))
  have hp := (hi.eigen_pos h₁ h₃ (r:=r) (by rw [map_sub,he,hv,smul_sub])).2.pair h₂ h₄
  rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,norm_modulus,real_inner_comm |v| v] at hp
  linarith

theorem Upper.simple (h : Upper A r) (hs : Symmetric A) (hm : Monotone A)
    (hi : Improves A) (hw : A w = r • w) (hp : Positive w) (hw' : w ≠ 0)
    (hv : A v = r • v) : v = (⟪v,w⟫/‖w‖^2) • w := by
  let a := ⟪v,w⟫/‖w‖^2
  let z := v - a • w
  have h₀ : ⟪w,z⟫ = 0 := by
    unfold z a
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm,
      div_mul_cancel₀ _ (by positivity : ‖w‖^2 ≠ 0),sub_self]
  have hz : A z = r • z := by
    unfold z
    rw [map_sub,map_smul,hv,hw,smul_sub,smul_comm a]
  apply sub_eq_zero.mp
  change z = 0
  by_contra hne
  rcases h.one_sign hs hm hi hz with h₁|h₂
  · exact (hp.pair h₁ hne).ne h₀.symm
  have H := hp.pair (neg_nonneg.mpr h₂) (neg_ne_zero.mpr hne)
  rw [inner_neg_right,h₀,neg_zero] at H
  exact lt_irrefl _ H

end NonLocalLib.Kernel.ProfileFlow
