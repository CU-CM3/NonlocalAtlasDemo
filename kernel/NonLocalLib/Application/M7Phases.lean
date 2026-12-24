module

public import NonLocalLib.Application.M7Young
public import NonLocalLib.Application.M7Minimum
public import NonLocalLib.Kernel.CellBox
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.M7

open NonLocalLib.Kernel.Optimality

/-!
# M7 · Interior variables for (Qᵏ) and (P)

Represent an admissible field by its interior values using §2.2.
The extension is the identity in Case 2. In Case 1 it solves (2.12).
All pairings use the pivot space L²(Ω).
-/

abbrev Phase {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ
abbrev Flux {X : Type*} [MeasurableSpace X] (μ : Measure X) (E : Type*)
    [NormedAddCommGroup E] := Lp E 2 μ

structure Phases {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  k : X → X → ℝ
  mass : ℝ
  rows : Rows μ ν k mass
  ext : Phase μ →L[ℝ] Phase ν
  C : Phase μ →L[ℝ] Phase μ
  convolution : ∀ u, ∀ᵐ x ∂μ, C u x = ∫ y, k x y * ext u y ∂ν
  symmetry : ∀ u v, ⟪C u,v⟫ = ⟪C v,u⟫
  ξ : X → ℝ
  A : Phase μ →L[ℝ] Phase μ
  weight : ∀ u, ∀ᵐ x ∂μ, A u x = ξ x * u x
  D : Phase μ →L[ℝ] Flux μ E

end NonLocalLib.Application.M7

namespace NonLocalLib.Application.M7.Phases

open NonLocalLib.Kernel.Optimality

variable {X E : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Phases μ ν E)

def Q (K : Set (Phase μ)) (old : Phase μ) (τ : ℝ) (u : Phase μ) :=
  u ∈ K ∧ ∀ v ∈ K, 0 ≤ ⟪L.A u - L.C u,v-u⟫ + τ⁻¹ * ⟪L.D (u-old),L.D (v-u)⟫

def P (K : Set (Phase μ)) (u w : Phase μ) :=
  u ∈ K ∧ ∀ v ∈ K, 0 ≤ ⟪L.A u - L.C u - w,v-u⟫

def energy (old : Phase μ) (τ : ℝ) (u : Phase μ) :=
  ⟪L.A u - L.C u,u⟫ / 2 + τ⁻¹ * ‖L.D (u-old)‖^2 / 2

def feasible (μ : Measure X) (m : ℝ) : Set (Phase μ) :=
  box μ (-1) 1 ∩ {z : Phase μ | (∫ x, z x ∂μ) = m}

theorem lower {ξ : ℝ} (b : ∀ᵐ x ∂μ, ξ ≤ L.ξ x) (u : Phase μ) :
    ξ * ‖u‖^2 ≤ ⟪L.A u,u⟫ := by
  rw [← real_inner_self_eq_norm_sq u,L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul ξ)
    (L2.integrable_inner _ _)
  filter_upwards [b,L.weight u] with x hx he
  rw [he,Real.inner_apply,Real.inner_apply]
  exact (mul_le_mul_of_nonneg_right hx (mul_self_nonneg (u x))).trans_eq (by ring)

theorem weight_symm (u v : Phase μ) : ⟪L.A u,v⟫ = ⟪L.A v,u⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L.weight u,L.weight v] with x hx hy
  rw [hx,hy,Real.inner_apply,Real.inner_apply]
  ring

variable {u v old w p : Phase μ} {τ : ℝ} {K : Set (Phase μ)}

theorem step_test (a : L.Q K old τ u) (b : L.Q K old τ v) :
    ⟪L.A (u-v),u-v⟫ + τ⁻¹ * ‖L.D (u-v)‖^2 ≤ ⟪L.C (u-v),u-v⟫ := by
  have i := a.2 v b.1
  have j := b.2 u a.1
  rw [← neg_sub u v,map_neg,inner_neg_right,inner_neg_right] at i
  rw [map_sub L.A,map_sub L.C,inner_sub_left,inner_sub_left,← real_inner_self_eq_norm_sq]
  rw [show L.D (u-v) = L.D (u-old)-L.D (v-old) by rw [← map_sub,sub_sub_sub_cancel_right]]
  simp only [inner_sub_left] at i j ⊢
  rw [show L.D (u-old)-L.D (v-old) = L.D (u-v) by rw [← map_sub,sub_sub_sub_cancel_right]]
  linarith only [i,j]

theorem time_test (a : L.P K u w) (b : L.P K v p) :
    ⟪L.A (u-v),u-v⟫ - ⟪w-p,u-v⟫ ≤ ⟪L.C (u-v),u-v⟫ := by
  have i := a.2 v b.1
  have j := b.2 u a.1
  rw [← neg_sub u v,inner_neg_right] at i
  rw [map_sub L.A,map_sub L.C]
  simp only [inner_sub_left] at i j ⊢
  linarith only [i,j]

#print axioms step_test
#print axioms time_test

end NonLocalLib.Application.M7.Phases
end
