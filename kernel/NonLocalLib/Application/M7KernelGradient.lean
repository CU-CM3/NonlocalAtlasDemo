module

public import NonLocalLib.Application.M7Phases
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

namespace NonLocalLib.Application.M7.Phases

/-!
# M7 · Gradients and exterior values

Represent ∇G by D with the pairing (2.4) on mean-free loads. The graph
of the weak gradient is kept explicit. Convolution is a valid test by
(H2), with its derivative represented by the differentiated kernel.
The quantitative estimate is obtained here from the two L¹ bounds,
including the separate contribution from the exterior collar.
-/

structure Smooth {X E : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Phases μ ν E) (ρ : Measure X) where
  grad : Phase μ → Flux μ E → Prop
  green : ∀ (u : Phase μ) v g, (∫ x, u x ∂μ) = 0 → grad v g → ⟪v,u⟫ = ⟪g,L.D u⟫
  separates : ∀ u : Phase μ, (∫ x, u x ∂μ) = 0 → L.D u = 0 → u = 0
  slope : Phase μ → Flux μ E
  weak : ∀ u, grad (L.C u) (slope u)
  derivative : X → X → E
  tested : ∀ u (v : Flux μ E), ⟪slope u,v⟫ =
    ∫ z : X × X, L.ext u z.2 * ⟪derivative z.1 z.2,v z.1⟫ ∂μ.prod ν
  B : ℝ
  gradient : Rows μ ν (fun x y => ‖derivative x y‖) B
  exterior : Phase μ → Phase ρ
  split : ∀ u, ‖L.ext u‖^2 = ‖u‖^2 + ‖exterior u‖^2
  CP : ℝ
  cross : Rows ρ μ L.k L.mass
  poincare : ∀ u, ‖exterior u‖^2 ≤ CP^2 *
    ∫ z : X × X, L.k z.1 z.2 * u z.2 * exterior u z.1 ∂ρ.prod μ

end NonLocalLib.Application.M7.Phases
namespace NonLocalLib.Application.M7.Phases.Smooth

variable {X E : Type*} [MeasurableSpace X] {μ ν ρ : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : Phases μ ν E} (H : L.Smooth ρ)

def ratio := 1 + H.CP^4 * L.mass^2

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] [MeasurableSpace E]
  [BorelSpace E] in
theorem ratio_pos : 0 < H.ratio := by unfold ratio; positivity

omit [IsFiniteMeasure ν] [MeasurableSpace E] [BorelSpace E] in
theorem exterior_norm (u : Phase μ) : ‖H.exterior u‖ ≤ H.CP^2 * L.mass * ‖u‖ := by
  have z := L.rows.nonneg
  rcases (norm_nonneg (H.exterior u)).eq_or_lt with h|h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_right _ h
  rw [← sq]
  refine (H.poincare u).trans ?_
  have j := (le_abs_self _).trans (H.cross.scalar u (H.exterior u))
  exact (mul_le_mul_of_nonneg_left j (sq_nonneg _)).trans_eq (by ring)

omit [IsFiniteMeasure ν] [MeasurableSpace E] [BorelSpace E] in
theorem extension (u : Phase μ) : ‖L.ext u‖ ≤ Real.sqrt H.ratio * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [H.split,mul_pow,Real.sq_sqrt H.ratio_pos.le]
  refine (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (H.exterior_norm u) 2)).trans_eq ?_
  unfold ratio
  ring

theorem mixed (u : Phase μ) (h : (∫ x, u x ∂μ) = 0) :
    ⟪L.C u,u⟫ ≤ H.B * Real.sqrt H.ratio * ‖u‖ * ‖L.D u‖ := by
  rw [H.green u _ _ h (H.weak u),H.tested]
  have j := (le_abs_self _).trans
    (H.gradient.vector (L.ext u) (L.D u) H.derivative (fun _ _ => rfl))
  exact j.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (H.extension u)
    H.gradient.nonneg).trans_eq (mul_assoc _ _ _).symm) (norm_nonneg _))

theorem zeroMean {u v : Phase μ} {m : ℝ}
    (hu : u ∈ feasible μ m) (hv : v ∈ feasible μ m) :
    (∫ x, (u-v : Phase μ) x ∂μ) = 0 := by
  rw [integral_congr_ae (Lp.coeFn_sub u v)]
  simp only [Pi.sub_apply]
  rw [integral_sub ((Lp.memLp u).integrable (by norm_num))
    ((Lp.memLp v).integrable (by norm_num)),show (∫ x, u x ∂μ) = m from hu.2,
    show (∫ x, v x ∂μ) = m from hv.2,sub_self]

-- claim: M7-result-3@1
/-- Corollary 3.1, p. 14. Cross-test two solutions of (Qᵏ), including
the Green penalty, the gap multiplier and the full convolution. For the
regional model the exterior measure and CP are zero. In Case 1 the
squared norm ratio is 1 + CP⁴ Cγ². The product criterion remains meaningful
when the gradient norm is zero. -/
theorem unique {m ξ τ : ℝ} {u v old : Phase μ}
    (_pos : 0 < ξ) (gap : ∀ᵐ x ∂μ, ξ ≤ L.ξ x) (step : 0 < τ)
    (small : τ * H.B^2 * (1 + H.CP^4 * L.mass^2) < 4*ξ)
    (hu : L.Q (feasible μ m) old τ u) (hv : L.Q (feasible μ m) old τ v) :
    u = v := by
  have z := zeroMean hu.1 hv.1
  have e := ((add_le_add (L.lower gap (u-v)) le_rfl).trans
    (L.step_test hu hv)).trans (H.mixed (u-v) z)
  let x := ‖u-v‖
  let d := ‖L.D (u-v)‖
  let a := H.B * Real.sqrt H.ratio
  change ξ*x^2 + τ⁻¹*d^2 ≤ a*x*d at e
  have c : τ*a^2 < 4*ξ := by
    rw [show a^2 = H.B^2 * H.ratio by unfold a; rw [mul_pow,Real.sq_sqrt H.ratio_pos.le],
      ← mul_assoc]
    exact small
  have j : τ*ξ*x^2 + d^2 ≤ τ*a*x*d := by
    have k := mul_le_mul_of_nonneg_left e step.le
    rw [mul_add,← mul_assoc τ τ⁻¹,mul_inv_cancel₀ step.ne',one_mul] at k
    linarith only [k]
  by_contra h
  have hx : 0 < x := norm_sub_pos_iff.mpr h
  have s := mul_lt_mul_of_pos_right c (show 0 < τ*x^2 by positivity)
  linarith only [j,s,sq_nonneg (2*d-τ*a*x)]

#print axioms unique

end NonLocalLib.Application.M7.Phases.Smooth
end
