module
public import NonLocalLib.Application.P19JumpBudget
public import NonLocalLib.Application.P19SliceGradient
public import NonLocalLib.Kernel.BulkSwap
public import NonLocalLib.Kernel.CombinedBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Joint elastic and surface estimate in the limit
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit Module
open NonLocalLib.Application.P19Slicing
variable {d k : ℕ} {q : Body d} {C K a β : ℝ} {W : ℝ → ℝ} {c : ℝ≥0∞}
variable {D : Set (Body d)} {u : Body d → Body d}

variable {ι : Type*} [Fintype ι]

/-- This is the sum of the bulk and jump energies in the normalization of
(5.6)–(5.8). The density is the symmetric part, even if the chosen
representative has a skew component. -/
def fractureEnergy (s : Deformation k D u) (B : OrthonormalBasis ι ℝ (Body d))
    (a β : ℝ) (W : ℝ → ℝ) :=
  ENNReal.ofReal (a * radialMass d W / (d+2:ℝ)) * strainMass B D s.strain +
    ENNReal.ofReal (2 * omega k / omega d * β * radialMass d W) *
      surface k (Body d) (jumpSet D u)

-- claim: P19-t6-4@1
/-- Joint bound from both conclusions of line compactness, after SBD
membership. For d = 2 and 3 the shear and dilation coefficients are
a times the radial mass divided by 4 and 5 respectively. -/
theorem elastic_surface (B : OrthonormalBasis ι ℝ (Body d))
    (s : Deformation k D u) (hd : d = k+1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (hj : Measurable W) (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t)
    (hW : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ β)
    (hs : ∀ᵐ p ∂lineMeasure (bondMeasure d (normalization d) W) (direction q),
      FiniteSBV (windowSet D (direction q) p) ((longitudinal hq).sectionAt (direction q) u p))
    (hu : UpperBound (lineMeasure (bondMeasure d (normalization d) W) (direction q))
      (fun p => griffith (windowSet D (direction q) p) a β
        ((longitudinal hq).sectionAt (direction q) u p)) c) :
    fractureEnergy s B a β W ≤ c := by
  rcases (radial_nonneg d hp).eq_or_lt with hr|hr
  · simp [fractureEnergy,← hr]
  have he : finrank ℝ (Body d) = k+1 := (finrank_euclideanSpace_fin ..).trans hd
  have hn := normalization_nonneg d
  let := weight_finite d hn ((hp 0 ⟨le_rfl,zero_lt_one⟩).trans (hW _ ⟨le_rfl,zero_lt_one⟩)) hW
  let : NeZero d := ⟨by omega⟩
  let F := fun ξ x => ⟪s.strain x (direction q ξ),direction q ξ⟫
  have hf : correctSlope (longitudinal hq) D u (direction q) F :=
    fun ξ => slice_derivative s he (dir_unit hq ξ)
  have hh := combined_budget s.cover.covered hd hk hq hn hj hp hW s.domain ha hb hf
    (fun ξ => s.vol_int _) (s.sections hd (normalization d) W hq) hs hu
  have ho := omega_pos d
  unfold F at hh
  rw [bulk_strain B s.density hj hp hW hr hn hq,← mul_assoc,← ENNReal.ofReal_mul ha,
    s.area_eq,normalization,omega_eq (finrank_euclideanSpace_fin ..),
    show β * ((omega d)⁻¹ * (radialMass d W * (2 * omega k))) =
      2 * omega k / omega d * β * radialMass d W by rw [div_eq_mul_inv]; ring,
    show a * ((omega d)⁻¹ * (omega d * radialMass d W) / (d+2:ℝ)) =
      a * radialMass d W / (d+2:ℝ) by field_simp] at hh
  exact hh

#print axioms elastic_surface

end NonLocalLib.Application.P19.IntegralGeometry
