module

public import NonLocalLib.Application.I6GradedAssembly
public import NonLocalLib.Application.I6GradedFully
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The base-mesh realization and the elliptic regularity input

Z is the ambient H¹ space, F its zero-boundary form domain, and ρ
a common cell-volume scale. The two change-of-variable comparisons
are stated for arbitrary nodal values and arbitrary piecewise constants.
No approximation estimate for either trial space is a field here.
Regular explicitly applies the H² estimate to the inverse operator.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {T : Board d h C N ι σ}


structure Coordinates (T : Board d h C N ι σ) (B : Base H F)
    (U : Submodule ℝ F) (W : Submodule ℝ H) (Z : Type*) [NormedAddCommGroup Z]
    (A ρ : ℝ) where
  physical : 0 < ρ
  factor : 0 ≤ A
  incl : F → Z
  field : Field d → Z
  read : Field d → H
  compare : ∀ u v, ‖u-v‖^2 ≤ A * ‖incl u - incl v‖^2
  nodal : (σ → ℝ) → F
  constants : (ι → ℝ) → H
  conform : ∀ a, (∀ j, T.boundary j → a j = 0) → nodal a ∈ U
  cellwise : ∀ a, constants a ∈ W
  scale : ∀ f a, (∀ j, T.boundary j → a j = 0) →
    h^2 * ‖field f - incl (nodal a)‖^2 ≤ A * ρ * ∑ i, (T.S i).error a f
  measure : ∀ f a, ‖read f - constants a‖^2 ≤ A * ρ * T.totalMean a f
  dirichlet : ∀ u : F, ∀ δ : ℝ, 0 < δ →
    ∃ f, ‖B.inc u - read f‖^2 ≤ δ ∧ ρ * T.totalGrad f ≤ A * ‖u‖^2 + δ

namespace Coordinates

variable (P : Coordinates T B U W Z A ρ)

def hasTwo (u : F) (Q : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ f, ‖P.incl u - P.field f‖^2 ≤ δ ∧
    ρ * T.mass f ≤ Q + δ ∧ T.edgeSize f δ

def Regular [CompleteSpace H] [CompleteSpace F] : Prop :=
  ∀ x : H, P.hasTwo (B.inc.adjoint x) (A * ‖x‖^2)

def meanSize (A : ℝ) (d : ℕ) := Real.sqrt (2*A^2*Region.pc d)

def linearSize (A C : ℝ) (d N : ℕ) :=
  Real.sqrt (2*A^3*Board.shapeFactor d C N)

omit [InnerProductSpace ℝ H] in
theorem aux_sq {u v z : H} : ‖u-z‖^2 ≤ 2*(‖u-v‖^2 + ‖v-z‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub u v z) 2).trans
  nlinarith only [sq_nonneg (‖u-v‖ - ‖v-z‖)]

theorem remove_eps {r t c : ℝ} (h : ∀ δ : ℝ, 0 < δ → r ≤ t + c*δ) : r ≤ t := by
  have hh : Continuous (fun δ : ℝ => t + c*δ) := by fun_prop
  have h' := (hh.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto
  simp only [mul_zero,add_zero] at h'
  exact ge_of_tendsto h' (eventually_mem_nhdsWithin.mono fun x hx => h x hx)

end Coordinates

end NonLocalLib.Application.I6.Graded
