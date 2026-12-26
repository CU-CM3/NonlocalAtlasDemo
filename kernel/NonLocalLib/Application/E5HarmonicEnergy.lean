module

public import NonLocalLib.Application.E5HarmonicGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The Dirichlet form of two compact half-space tests

The calculation works for arbitrary pairs of separated functions, hence
by bilinearity for their real span. This specifies the energy completion
without prescribing any harmonic extension in the definition.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Harmonic
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

def face (u : tests E) := bridge E oneOrder (jumpTest E oneOrder u)

theorem face_lift (u : tests E) :
    Lift (bond E 1) u.val (inverse E oneOrder (face u)) := by
  change Lift _ _ ((bridge E oneOrder).symm (bridge E oneOrder (jumpTest E oneOrder u))).val
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact difference_lift oneOrder u

theorem face_pair (u v : tests E) :
    Integrable (fun ξ => rate ξ * ⟪spectrum u ξ,spectrum v ξ⟫) ∧
    ⟪face u,face v⟫ = ∫ ξ, rate ξ * ⟪spectrum u ξ,spectrum v ξ⟫ := by
  have h : (fun ξ => ⟪(face u).val ξ,(face v).val ξ⟫) =ᵐ[volume]
      fun ξ => rate ξ * ⟪spectrum u ξ,spectrum v ξ⟫ := by
    filter_upwards [multiplier oneOrder u,multiplier oneOrder v] with ξ hu hv
    simp only [face,hu,hv,weighted,Real.rpow_one,real_inner_smul_left,real_inner_smul_right]
    rw [← mul_assoc,← sq,Real.sq_sqrt (by positivity)]
    rfl
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (face u).val (face v).val).congr h,?_⟩
  change ⟪(face u).val,(face v).val⟫ = _
  rw [L2.inner_def]
  exact integral_congr_ae h

omit [Nontrivial E] in
theorem mode_pair (p q : Height) (u v : tests E) :
    ⟪mode p u,mode q v⟫ =
      ∫ ξ, (∫ y, p.residual (rate ξ) y * q.residual (rate ξ) y ∂vertical) *
        ⟪spectrum u ξ,spectrum v ξ⟫ := by
  have h : (fun z => ⟪mode p u z,mode q v z⟫) =ᵐ[cylinder E]
      fun z => ⟪probe p u z,probe q v z⟫ := by
    filter_upwards [mode_rep p u,mode_rep q v] with z hu hv
    rw [hu,hv]
  rw [L2.inner_def,integral_congr_ae h,integral_prod _ (inner_int (probe_mem p u) (probe_mem q v))]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  dsimp only
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [probe,real_inner_smul_left,real_inner_smul_right,mul_assoc]
    ring

variable {ι : Type*} [Fintype ι]

theorem dirichlet (e : OrthonormalBasis ι ℝ E) (p q : Height) (u v : tests E) :
    ⟪mode p u,mode q v⟫ + ⟪p.val 0 • face u,q.val 0 • face v⟫ =
      (∫ y, deriv p.val y * deriv q.val y ∂vertical) * (∫ x, u.val x * v.val x) +
      (∫ y, p.val y * q.val y ∂vertical) *
        ∑ i, ∫ x, fderiv ℝ u.val x (e i) * fderiv ℝ v.val x (e i) := by
  let X := fun ξ => ⟪spectrum u ξ,spectrum v ξ⟫
  let A := ∫ y, deriv p.val y * deriv q.val y ∂vertical
  let B := ∫ y, p.val y * q.val y ∂vertical
  let C := p.val 0 * q.val 0
  have hi : Integrable X := by
    unfold X
    rw [spectrum_eq,spectrum_eq]
    exact schwartz_int _ _
  obtain ⟨h₁,hg⟩ := gradient u v e
  obtain ⟨h₂,ht⟩ := face_pair u v
  have ha : Integrable (fun ξ => A * X ξ + B * (rate ξ ^ 2 * X ξ)) :=
    (hi.const_mul _).add (h₁.const_mul _)
  have hs : ⟪p.val 0 • face u,q.val 0 • face v⟫ = C * ⟪face u,face v⟫ := by
    exact (real_inner_smul_left (face u) (q.val 0 • face v) (p.val 0)).trans
      ((congrArg (p.val 0 * ·) (real_inner_smul_right (face u) (face v) (q.val 0))).trans
        (mul_assoc _ _ _).symm)
  rw [mode_pair,hs,ht,← hg,← horizontal u v]
  have he : (fun ξ => (∫ y, p.residual (rate ξ) y * q.residual (rate ξ) y ∂vertical) *
      ⟪spectrum u ξ,spectrum v ξ⟫) =
      fun ξ => A * X ξ + B * (rate ξ ^ 2 * X ξ) - C * (rate ξ * X ξ) := by
    funext ξ
    have h := p.energy q (rate ξ)
    rw [eq_sub_iff_add_eq.mpr h]
    unfold X A B C
    ring
  change _ + C * (∫ ξ, rate ξ * X ξ) = A * (∫ ξ, X ξ) + B * ∫ ξ, rate ξ ^ 2 * X ξ
  rw [he,integral_sub ha (h₂.const_mul _),integral_add (hi.const_mul _) (h₁.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,sub_add_cancel]

end NonLocalLib.Application.E5Harmonic
