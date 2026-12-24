module

public import NonLocalLib.Kernel.Calculus
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Weighted point operators and their transpose

Arbitrary weights enter on the starting endpoint. The resulting adjoint
is a weighted row integral of the two-point adjoint. The sign rules
between different operators require additional centering and symmetry.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Kernel.EdgeKernel

open Interaction

variable {X E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace X] {μ : Measure X} {ω : X → X → ℝ}
    {K : EdgeKernel X E F} {L : EdgeKernel X F E}

def liftField (ω : X → X → ℝ) (v : X → E) (x y : X) : E := ω x y • v x

def weighted (K : EdgeKernel X E F) (μ : Measure X) (ω : X → X → ℝ) (v : X → E) :=
  K.point μ (liftField ω v)

def dualRow (K : EdgeKernel X E F) (ω : X → X → ℝ) (u : X → F) (x y : X) : E :=
  ω x y • K.dual u x y

def weightedDual (K : EdgeKernel X E F) (μ : Measure X) (ω : X → X → ℝ) (u : X → F) :=
  net μ (K.dualRow ω u)

/-- Both pairings are genuine integrals and agree for every admissible
pair of input fields. No symmetry of the weight is imposed here. -/
def WeightedAdjoint (K : EdgeKernel X E F) (μ : Measure X) (ω : X → X → ℝ) : Prop :=
  ∀ (u : X → F) (v : X → E), K.PairIntegrable μ μ u (liftField ω v) →
    (∀ᵐ x ∂μ, Integrable (K.dualRow ω u x) μ) →
    Integrable (fun x => ⟪u x, K.weighted μ ω v x⟫) μ ∧
    Integrable (fun x => ⟪K.weightedDual μ ω u x, v x⟫) μ ∧
    (∫ x, ⟪u x, K.weighted μ ω v x⟫ ∂μ) =
      ∫ x, ⟪K.weightedDual μ ω u x, v x⟫ ∂μ

theorem weighted_adjoint [CompleteSpace E] [CompleteSpace F]
    (K : EdgeKernel X E F) (μ : Measure X) [SFinite μ] (ω : X → X → ℝ) :
    K.WeightedAdjoint μ ω := by
  intro u v h hr
  have he : (fun x => ∫ y, ⟪K.dual u x y, liftField ω v x y⟫ ∂μ) =ᵐ[μ]
      fun x => ⟪K.weightedDual μ ω u x, v x⟫ := by
    filter_upwards [hr] with x hx
    rw [real_inner_comm (v x), weightedDual, net]
    refine Eq.trans ?_ ((innerSL ℝ (v x)).integral_comp_comm hx)
    apply integral_congr_ae
    filter_upwards with y
    change ⟪K.dual u x y, liftField ω v x y⟫ = ⟪v x, K.dualRow ω u x y⟫
    rw [liftField, dualRow, real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  refine ⟨h.test, h.dual.integral_prod_left.congr he, ?_⟩
  exact (pairing h).trans ((integral_prod _ h.dual).trans (integral_congr_ae he))

/-- For signs, only the two parts of a weighted row have to be integrable. -/
def RowData (K : EdgeKernel X E F) (μ : Measure X) (ω : X → X → ℝ)
    (v : X → E) (x : X) : Prop :=
  Integrable (fun y => ω x y • K.act x y (v x)) μ ∧
  Integrable (fun y => ω x y • K.act x y (v y)) μ

theorem weighted_sign {σ : ℝ} (hact : ∀ x y e, L.adj x y e = σ • K.act x y e)
    (hsym : ∀ x y, ω y x = ω x y) (v : X → E) (x : X) (hrow : K.RowData μ ω v x)
    (hzero : (∫ y, ω x y • K.act x y (v x) ∂μ) = 0) :
    L.weightedDual μ ω v x = (-σ) • K.weighted μ ω v x := by
  have hp : K.weighted μ ω v x =
      ∫ y, ω x y • K.act x y (v x) + ω x y • K.act x y (v y) ∂μ := by
    unfold weighted point net
    simp only [edge, liftField, map_add, map_smul, hsym x]
  have hd : L.weightedDual μ ω v x =
      ∫ y, σ • (ω x y • K.act x y (v x) - ω x y • K.act x y (v y)) ∂μ := by
    unfold weightedDual net
    apply integral_congr_ae
    filter_upwards with y
    rw [dualRow, dual, hact, map_sub, smul_comm, smul_sub]
  rw [hp, hd, integral_smul, integral_sub hrow.1 hrow.2, integral_add hrow.1 hrow.2,
    hzero, zero_sub, zero_add, smul_neg, neg_smul]

section Centering

variable [AddCommGroup X] [MeasurableAdd₂ X] [MeasurableNeg X]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- Vanishing of an odd row centered at x. -/
theorem centered_zero (x : X) (f : X → F) (ho : ∀ z, f (x - z) = -f (x + z)) :
    (∫ y, f y ∂μ) = 0 := by
  rw [← integral_add_left_eq_self f x]
  have hh : (∫ z, f (x + z) ∂μ) = -(∫ z, f (x + z) ∂μ) := by
    conv_lhs => rw [← integral_neg_eq_self (fun z => f (x + z)) μ]
    simp only [← sub_eq_add_neg, ho, integral_neg]
  have h : (2 : ℝ) • (∫ z, f (x + z) ∂μ) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hh
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem centered_sign {σ : ℝ} (hact : ∀ x y e, L.adj x y e = σ • K.act x y e)
    (hsym : ∀ x y, ω y x = ω x y)
    (heven : ∀ x z, ω x (x - z) = ω x (x + z))
    (hodd : ∀ x z v, K.act x (x - z) v = -K.act x (x + z) v)
    (v : X → E) (x : X) (hrow : K.RowData μ ω v x) :
    L.weightedDual μ ω v x = (-σ) • K.weighted μ ω v x := by
  apply weighted_sign hact hsym v x hrow
  apply centered_zero x
  intro z
  rw [heven, hodd, smul_neg]

end Centering

end NonLocalLib.Kernel.EdgeKernel
