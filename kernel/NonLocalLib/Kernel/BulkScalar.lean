module
public import NonLocalLib.Kernel.BulkSwap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unsymmetrized scalar directional energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}

theorem angular_scalar [NeZero d] (hj : Measurable W)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, 0 ≤ W r) (hW : ∀ r ∈ Ico (0:ℝ) 1, W r ≤ K)
    (hq : ‖q‖ = 1) (v : Body d) :
    (∫⁻ ξ, ENNReal.ofReal (⟪v,direction q ξ⟫^2) ∂bondMeasure d 1 W) =
      ENNReal.ofReal (omega d * radialMass d W) * ENNReal.ofReal (‖v‖^2) := by
  have hK := (hp 0 ⟨le_rfl,zero_lt_one⟩).trans (hW _ ⟨le_rfl,zero_lt_one⟩)
  let := weight_finite d zero_le_one hK hW
  have hi := angle_int (μ:=bondMeasure d 1 W) hq (G:=fun z => ⟪v,z⟫^2) (by fun_prop)
  have hh := bond_angular_product hj hK (fun r hr => ⟨hp r hr,hW r hr⟩) hq v v
  simp_rw [← sq] at hh
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    hh,real_inner_self_eq_norm_sq,omega_eq (finrank_euclideanSpace_fin ..),
    ENNReal.ofReal_mul' (sq_nonneg _)]

def gradientMass (D : Set (Body d)) (G : Body d → Body d) :=
  ∫⁻ x in D, ENNReal.ofReal (‖G x‖^2)

theorem bulk_scalar [NeZero d] {D : Set (Body d)} {G : Body d → Body d}
    (hi : IntegrableOn G D) (hj : Measurable W)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, 0 ≤ W r) (hW : ∀ r ∈ Ico (0:ℝ) 1, W r ≤ K) (hq : ‖q‖ = 1) :
    (∫⁻ ξ, bulkMass D (fun x => ⟪G x,direction q ξ⟫) ∂bondMeasure d 1 W) =
      ENNReal.ofReal (omega d * radialMass d W) * gradientMass D G := by
  let := weight_finite d zero_le_one ((hp 0 ⟨le_rfl,zero_lt_one⟩).trans (hW _ ⟨le_rfl,zero_lt_one⟩)) hW
  have hg : Continuous (fun p : Body d × Body d => ⟪p.2,p.1⟫) := by fun_prop
  refine (bulk_swap (F:=G) (D:=D) hi.aemeasurable q hg.measurable).trans ?_
  rw [gradientMass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => angular_scalar hj hp hW hq _

#print axioms angular_scalar
#print axioms bulk_scalar

end NonLocalLib.Kernel.Slicing
