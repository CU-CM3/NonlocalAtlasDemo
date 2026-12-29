module
public import NonLocalLib.Kernel.ElasticPolar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth angular moment for two different symmetric strains
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {ι : Type*} [Fintype ι] {d : ℕ} {q : Body d} {C K : ℝ} {W : ℝ → ℝ}

/-- This contraction includes the radial and ball normalization, but no
cohesive derivative. The latter is a separate factor in a first variation. -/
theorem contract_two [NeZero d] (B : OrthonormalBasis ι ℝ (Body d))
    (L M : Body d →L[ℝ] Body d) (hj : Measurable W)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, 0 ≤ W r) (hW : ∀ r ∈ Ico (0:ℝ) 1, W r ≤ K)
    (hr : 0 < radialMass d W) (hC : 0 ≤ C) (hq : ‖q‖ = 1) :
    (∫ ξ, ⟪L (direction q ξ),direction q ξ⟫ * ⟪M (direction q ξ),direction q ξ⟫
      ∂bondMeasure d C W) =
      C * (omega d * radialMass d W) / (d+2:ℝ) * elasticPair B L M := by
  let := weight_finite d hC ((hp 0 ⟨le_rfl,zero_lt_one⟩).trans (hW _ ⟨le_rfl,zero_lt_one⟩)) hW
  let A (T : Body d →L[ℝ] Body d) (ξ : Body d) := ⟪T (direction q ξ),direction q ξ⟫
  let μ := bondMeasure d C W
  have hs (T : Body d →L[ℝ] Body d) : Integrable (fun ξ => (A T ξ)^2) μ :=
    angle_int hq (G := fun z => ⟪T z,z⟫^2) (by fun_prop)
  have hi : Integrable (fun ξ => A L ξ * A M ξ) μ :=
    angle_int hq (G := fun z => ⟪L z,z⟫ * ⟪M z,z⟫) (by fun_prop)
  have he : (∫ ξ, (A (L+M) ξ)^2 ∂μ) = (∫ ξ, (A L ξ)^2 ∂μ) +
      (∫ ξ, (A M ξ)^2 ∂μ) + 2 * ∫ ξ, A L ξ * A M ξ ∂μ := by
    rw [← integral_const_mul, ← integral_add (hs L) (hs M),
      ← integral_add (show Integrable (fun ξ => A L ξ ^ 2 + A M ξ ^ 2) μ from
        (hs L).add (hs M)) (hi.const_mul 2)]
    apply integral_congr_ae
    filter_upwards with ξ
    have hz : A (L+M) ξ = A L ξ + A M ξ := inner_add_left _ _ _
    rw [hz]
    ring
  have eq (T : Body d →L[ℝ] Body d) : (∫ ξ, (A T ξ)^2 ∂μ) =
      C * (omega d * radialMass d W) / (d+2:ℝ) * elasticShape B T :=
    contract_square B T hj hp hW hr hC hq
  rw [eq,eq,eq,elastic_polarization] at he
  change (∫ ξ, A L ξ * A M ξ ∂μ) = _
  linarith only [he]

#print axioms contract_two

end NonLocalLib.Kernel.Slicing
