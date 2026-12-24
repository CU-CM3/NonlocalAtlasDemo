module

public import NonLocalLib.Application.N10Weights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncation in a weighted cylinder

The fields B, X, Y represent horizontal slices of the solution, its
horizontal gradient and its vertical derivative. The measure includes
the weight. The input is an energy-space realization with a trace and
piecewise C¹ vertical multipliers. There is no decay, test identity,
Galerkin estimate or bound on a cutoff error in the input.
-/

@[expose] public section

noncomputable section
open Real MeasureTheory
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N10.Cylinder

variable {E X H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {μ : Measure ℝ} {Z k : ℝ}

/-- Model of horizontal slices. The space M represents the zero
extension of the truncated energy space. The supported-product
property specifies the homogeneous top condition. -/
structure Slices (E X H G : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (μ : Measure ℝ) (Z k : ℝ) where
  B : E → ℝ → H
  D : E → ℝ → X
  J : E → ℝ → H
  tr : E →L[ℝ] G
  M : Submodule ℝ E
  pairing : ∀ u v, Integrable (fun z => ⟪D u z,D v z⟫ + ⟪J u z,J v z⟫) μ
  formula : ∀ u v, ⟪u,v⟫ = ∫ z, ⟪D u z,D v z⟫ + ⟪J u z,J v z⟫ ∂μ
  gap : ∀ u, ∀ᵐ z ∂μ, k * ‖B u z‖ ≤ ‖D u z‖
  multiply : (ℝ → ℝ) → E → E
  product : ∀ {p d}, Admissible Z p d → ∀ u, ∀ᵐ z ∂μ,
    D (multiply p u) z = p z • D u z ∧
    J (multiply p u) z = p z • J u z + d z • B u z
  base : ∀ {p d}, Admissible Z p d → ∀ u, tr (multiply p u) = p 0 • tr u
  top : ∀ {p d}, Admissible Z p d → (∀ z, Z ≤ z → p z = 1) →
    ∀ u, u - multiply p u ∈ M

namespace Slices

variable (S : Slices E X H G μ Z k)

def energy (u : E) (z : ℝ) := ‖S.D u z‖^2 + ‖S.J u z‖^2
def flux (u : E) (z : ℝ) := if z < Z/2 then ⟪S.J u z,S.B u z⟫ else 0

lemma integrable (u : E) : Integrable (S.energy u) μ := by
  unfold energy
  simpa only [real_inner_self_eq_norm_sq] using S.pairing u u

lemma normSq (u : E) : ‖u‖^2 = ∫ z, S.energy u z ∂μ := by
  simpa only [energy,real_inner_self_eq_norm_sq] using S.formula u u

lemma crossing (hk : 0 < k) (u : E) :
    ∀ᵐ z ∂μ, 2*k*|S.flux u z| ≤ S.energy u z := by
  filter_upwards [S.gap u] with z h
  unfold energy flux
  split
  · refine mixed hk (norm_nonneg _) h ?_
    rw [mul_comm]
    exact abs_real_inner_le_norm _ _
  · simp only [abs_zero,mul_zero]; positivity

lemma exponential_test (hk : 0 < k) (hz : 1 ≤ Z) (u : E) (g : G →L[ℝ] ℝ)
    (weak : ∀ v, ⟪u,v⟫ = g (S.tr v)) :
    Integrable (fun z => w k Z z * S.energy u z) μ ∧
    Integrable (fun z => w k Z z * S.flux u z) μ ∧
    (∫ z, w k Z z * S.energy u z ∂μ) + k * (∫ z, w k Z z * S.flux u z ∂μ)
        = ∫ z, S.energy u z ∂μ := by
  have ok := exponential (Z := Z) hk
  obtain ⟨C,hC⟩ := ok.bound
  have a : Integrable (fun z => w k Z z * S.energy u z) μ :=
    (S.integrable u).bdd_mul (c := C) ok.cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact (hC z).1)
  let v := S.multiply (w k Z) u
  let P := fun z => ⟪S.D u z,S.D v z⟫ + ⟪S.J u z,S.J v z⟫
  have q : ∀ᵐ z ∂μ, P z = w k Z z * S.energy u z + k * (w k Z z * S.flux u z) := by
    filter_upwards [S.product ok u] with z h
    dsimp only [P,v,energy,flux]
    rw [h.1,h.2,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      weightSlope]
    split <;> ring
  have b : Integrable (fun z => w k Z z * S.flux u z) μ := by
    have ip : Integrable P μ := S.pairing u v
    refine ((ip.sub a).const_mul k⁻¹).congr ?_
    filter_upwards [q] with z h
    change k⁻¹ * (P z - w k Z z * S.energy u z) = _
    rw [h,add_sub_cancel_left,inv_mul_cancel_left₀ hk.ne']
  refine ⟨a,b,?_⟩
  have eq : S.tr v = S.tr u := by
    dsimp only [v]
    rw [S.base ok u]
    simp [w,min_eq_left (show (0:ℝ) ≤ Z/2 from by linarith)]
  have ident := S.formula u v
  change ⟪u,v⟫ = ∫ z, P z ∂μ at ident
  rw [weak,eq,← weak u,real_inner_self_eq_norm_sq,S.normSq,integral_congr_ae q,
    integral_add a (b.const_mul k),integral_const_mul] at ident
  exact ident.symm

end Slices

end NonLocalLib.Application.N10.Cylinder
