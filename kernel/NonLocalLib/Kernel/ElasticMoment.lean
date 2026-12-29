module
public import NonLocalLib.Kernel.ElasticContraction
public import NonLocalLib.Kernel.BoundedReading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact isotropic energy density from the fourth angular moment
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}
variable {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (Body d)) (L : Body d →L[ℝ] Body d)

theorem expand_square (z : Body d) :
    ⟪L z,z⟫^2 = ∑ i, ∑ j, product4 (strain L (B i)) (B i) (strain L (B j)) (B j) z := by
  rw [strain_split B L,sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [product4,← mul_assoc]

theorem contract_square [NeZero d] (hj : Measurable W)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, 0 ≤ W r) (hW : ∀ r ∈ Ico (0:ℝ) 1, W r ≤ K)
    (hr : 0 < radialMass d W) (hC : 0 ≤ C) (hq : ‖q‖ = 1) :
    (∫ ξ, ⟪L (direction q ξ),direction q ξ⟫^2 ∂bondMeasure d C W) =
      C * (omega d * radialMass d W) / (d+2:ℝ) * elasticShape B L := by
  let := weight_finite d hC ((hp 0 ⟨le_rfl,zero_lt_one⟩).trans (hW _ ⟨le_rfl,zero_lt_one⟩)) hW
  let F (i j : ι) (ξ : Body d) :=
    product4 (strain L (B i)) (B i) (strain L (B j)) (B j) (direction q ξ)
  have hi (i j : ι) : Integrable (F i j) (bondMeasure d C W) := quad_int hq _ _ _ _
  simp_rw [expand_square B L]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    ← trace_contract,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => bond_fourth hj hp hW hr hC _ _ _ _ _

theorem angular_strain [NeZero d] (hj : Measurable W)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, 0 ≤ W r) (hW : ∀ r ∈ Ico (0:ℝ) 1, W r ≤ K)
    (hr : 0 < radialMass d W) (hC : 0 ≤ C) (hq : ‖q‖ = 1) :
    (∫⁻ ξ, ENNReal.ofReal (⟪L (direction q ξ),direction q ξ⟫^2) ∂bondMeasure d C W) =
      ENNReal.ofReal (C * (omega d * radialMass d W) / (d+2:ℝ)) *
        ENNReal.ofReal (elasticShape B L) := by
  let := weight_finite d hC ((hp 0 ⟨le_rfl,zero_lt_one⟩).trans (hW _ ⟨le_rfl,zero_lt_one⟩)) hW
  have hi := angle_int (μ:=bondMeasure d C W) hq
    (G:=fun z => ⟪L z,z⟫^2) (by fun_prop)
  have := omega_pos d
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    contract_square B L hj hp hW hr hC hq,ENNReal.ofReal_mul (by positivity)]

#print axioms expand_square
#print axioms contract_square
#print axioms angular_strain

end NonLocalLib.Kernel.Slicing
