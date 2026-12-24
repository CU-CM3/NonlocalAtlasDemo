module

public import NonLocalLib.Application.S12Static
public import NonLocalLib.Application.N2ElasticAdjoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Identifying the weak form of the two physical operators

Pair both directions in the bond operator before integration.
In the gradient term use translation in the L² inner product.
The measure includes the squared bond length. Each of the two
first differences therefore carries a normalized directional factor.
-/

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace Classical
open NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.SourceForm
open NonLocalLib.Application.N2.Elastic

namespace NonLocalLib.Application.S12.Static

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ μ lam : ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "I" => Fin (finrank ℝ E)
local notation "d" => (finrank ℝ E : ℝ)
local notation "ν" => momentLaw E k


def directed (δ : ℝ) (U V : VectorField E) (z : E) :=
  (δ * ‖z‖ ^ 2)⁻¹ * ⟪strain U δ z, project V z⟫

theorem shift_strain (δ : ℝ) (U : VectorField E) (z : E) :
    move (-(δ • z)) (strain U δ z) = strain U δ (-z) := by
  simp only [strain,mixed,diff,project_neg,map_smul,map_sub,move_comp,neg_add_cancel,
    move_zero,norm_neg,smul_neg,map_neg,neg_sub_neg]

theorem directions (δ : ℝ) (U V : VectorField E) (z : E) :
    directed δ U V z + directed δ U V (-z) = -⟪strain U δ z,strain V δ z⟫ := by
  have a : ⟪strain U δ z,move (δ • z) (project V z)⟫ =
      ⟪strain U δ (-z),project V z⟫ := by
    rw [real_inner_comm,move_adj,shift_strain,real_inner_comm]
  conv_rhs => rhs; rhs; rw [strain, mixed, diff]
  simp only [directed, norm_neg, project_neg,inner_neg_right,real_inner_smul_right,
    inner_sub_right,a]
  ring

def bondOperator (k : ℝ → ℝ) (δ : ℝ) (U V : VectorField E) :=
  (∫ z, (directed δ U V z + directed δ U V (-z)) ∂momentLaw E k) / 2

def gradientOperator (k : ℝ → ℝ) (δ : ℝ) (g : X) (V : VectorField E) :=
  ∫ z, ∑ i, ⟪V i,axisSlope i δ g z⟫ ∂momentLaw E k

theorem weak_gradient (p : Profile E k) {V : VectorField E}
    (v : V ∈ domain Ω k δ) (g : X) :
    gradientOperator k δ g V = -⟪g,dilation k δ V⟫ := by
  let := moment_finite p
  have j : Integrable (strain V δ) ν := v.2.integrable (by norm_num)
  rw [dilation, ← integral_inner j, ← integral_neg, gradientOperator, ← law_neg p]
  apply integral_congr_ae
  filter_upwards with z
  rw [real_inner_comm, strain_adj, Finset.sum_neg_distrib, neg_neg]

theorem weak_bond (k : ℝ → ℝ) (δ : ℝ) (U V : VectorField E) :
    bondOperator k δ U V = -bond k δ U V / 2 := by
  simp only [bondOperator, directions, integral_neg, bond]

-- claim: S12-T2.1@1
/-- Equations (1), (5)–(8) in the weak form. Pairing the signed
operator with any test in the same energy space gives the bilinear
form used in the coercivity estimate. The two choices of coefficients
are (16,2) and (30,3) in dimensions two and three respectively. -/
theorem operator_identity [Nontrivial E] (p : Profile E k) (μ lam : ℝ)
    (U V : domain Ω k δ) :
    -(2*d*(d+2)*μ/d * bondOperator k δ U.val V.val +
      d*d*(lam-μ)/d^2 * gradientOperator k δ (dilation k δ U.val) V.val) =
        form k δ μ lam U.val V.val := by
  have h : 0 < d := Nat.cast_pos.mpr (finrank_pos (R := ℝ))
  rw [weak_gradient p V.property, weak_bond, form]
  field_simp
  ring

#print axioms operator_identity

end NonLocalLib.Application.S12.Static
