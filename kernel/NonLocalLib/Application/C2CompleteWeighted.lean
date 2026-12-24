module

public import NonLocalLib.Application.C2CompleteOperators
public import NonLocalLib.Kernel.WeightedCalculus
public import NonLocalLib.Kernel.TensorCalculus

/-!
# C2 · Weighted operator identities

Du, Gunzburger, Lehoucq and Zhou, Oxford manuscript dated
7 September 2011, PDF pp. 24–26, equations (5.4)–(5.7).
The weight multiplies the value at the first endpoint. No
permutation of its two arguments is made in the adjoint.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete
open MeasureTheory NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction
open scoped RealInnerProductSpace

variable {n k : ℕ}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Adjoint in the pairing sense. The proposed adjoint acts on
arbitrary tests for which the rows and the two Fubini products
exist. Both resulting integral pairings are proved integrable. -/
def WeightedPair (K : EdgeKernel (R n) E F) (ω : R n → R n → ℝ)
    (A : (R n → F) → R n → E) : Prop :=
  ∀ (u : R n → F) (v : R n → E), Pair volume K u (liftField ω v) →
    (∀ᵐ x ∂volume, Integrable (K.dualRow ω u x)) →
    Integrable (fun x => ⟪u x, K.weighted volume ω v x⟫) ∧
    Integrable (fun x => ⟪A u x, v x⟫) ∧
    (∫ x, ⟪u x, K.weighted volume ω v x⟫) = ∫ x, ⟪A u x, v x⟫

theorem weighted_pair [CompleteSpace E] [CompleteSpace F]
    (K : EdgeKernel (R n) E F) (ω : R n → R n → ℝ) :
    WeightedPair K ω (fun u x => ∫ y, ω x y • K.dual u x y) := by
  intro u v h hr
  have e : (fun x => ∫ y, ⟪K.dual u x y, liftField ω v x y⟫) =ᵐ[volume]
      fun x => ⟪∫ y, ω x y • K.dual u x y, v x⟫ := by
    filter_upwards [hr] with x hx
    rw [real_inner_comm (v x)]
    refine Eq.trans ?_ ((innerSL ℝ (v x)).integral_comp_comm hx)
    apply integral_congr_ae
    filter_upwards with y
    change ⟪K.dual u x y, liftField ω v x y⟫ = ⟪v x, K.dualRow ω u x y⟫
    rw [liftField, dualRow, real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  exact ⟨h.outer, h.dual.integral_prod_left.congr e,
    h.pairing.trans ((integral_prod _ h.dual).trans (integral_congr_ae e))⟩

-- claim: C2-P5.5@1
/-- Proposition 5.5, all of (5.5a)–(5.5c), for an arbitrary
nonnegative weight, possibly asymmetric. Each displayed row
integral is identified by testing against the corresponding
operator in (5.4) in the whole-space pairing. -/
theorem weighted_adjoint_identities (P : Operators n k) (ω : R n → R n → ℝ)
    (_hω : ∀ x y, 0 ≤ ω x y) :
    WeightedPair P.D ω (fun u x => ∫ y, ω x y • ((u x-u y) • P.α x y)) ∧
    WeightedPair P.G ω (fun v x => ∫ y, ω x y * ⟪v x-v y, P.β x y⟫) ∧
    WeightedPair P.C ω (fun w x => ∫ y, ω x y • crossLeft (P.γ x y) (w y-w x)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Operators.D, dual_divergence] using weighted_pair P.D ω
  · simpa only [Operators.G, dual_gradient, smul_eq_mul] using weighted_pair P.G ω
  · simpa only [Operators.C, dual_curl] using weighted_pair P.C ω

-- claim: C2-C5.1@1
/-- Corollary 5.1, equations (5.6)–(5.7), with ℓ by k tensors
represented by their Euclidean coordinates indexed by row and
column. The Euclidean pairing of these coordinates is the
Frobenius pairing. The pointwise outer product specifies every
entry of the two-point adjoint. -/
theorem tensor_adjoint (ℓ : ℕ) (α : R n → R n → R k)
    (ha : ∀ x y, α y x = -α x y) (ω : R n → R n → ℝ) (_hω : ∀ x y, 0 ≤ ω x y) :
    WeightedPair (tensorDiv ℓ α ha) ω
      (fun u x => ∫ y, ω x y • outer (α x y) (u x-u y)) ∧
    ∀ (u : R n → R ℓ) (x y : R n) (i : Fin ℓ) (j : Fin k),
      (tensorDiv ℓ α ha).dual u x y (i,j) = (u x i-u y i)*α x y j := by
  refine ⟨weighted_pair _ _, ?_⟩
  intro u x y i j
  rfl

#print axioms weighted_adjoint_identities
#print axioms tensor_adjoint

end NonLocalLib.Application.C2Complete
