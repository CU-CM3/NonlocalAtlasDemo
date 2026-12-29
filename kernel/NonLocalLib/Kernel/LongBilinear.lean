module
public import NonLocalLib.Kernel.LongFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear material work and the full derivative factor
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {q x ξ : Body d} {U : Set (Body d)} {φ : Body d → Body d}
    {L : Body d → ℝ} {δ : ℕ → ℝ} {μ : Measure (Body d)}
    {G : Body d → Body d →L[ℝ] Body d}
open NonLocalLib.Kernel.Slicing

theorem long_bilinear [NeZero d] {ι : Type*} [Fintype ι]
    (B : OrthonormalBasis ι ℝ (Body d)) {A : Body d → Body d →L[ℝ] Body d}
    (hj : Measurable J) (hp : ∀ r ∈ Ico (0:ℝ) 1, 0 ≤ J r)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ≤ K)
    (hr : 0 < radialMass d J) (hC : 0 ≤ C) (hq : ‖q‖ = 1)
    (hi : Integrable (fun y => longRate q G y * longRate q A y)
      ((bondMeasure d C J).prod (volume.restrict U))) :
    (∫ y, longRate q G y * longRate q A y ∂(bondMeasure d C J).prod (volume.restrict U)) =
      C * (omega d * radialMass d J) / (d+2:ℝ) * ∫ x in U, elasticPair B (G x) (A x) := by
  let := weight_finite d hC ((hp 0 ⟨le_rfl,zero_lt_one⟩).trans (hJ _ ⟨le_rfl,zero_lt_one⟩)) hJ
  rw [integral_prod_symm _ hi,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => contract_two B (G x) (A x) hj hp hJ hr hC hq)

theorem long_multiply [IsFiniteMeasure μ] [IsFiniteMeasure (volume.restrict U)]
    (hq : ‖q‖ = 1) (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (hg : MemLp (longRate q G) 2 (μ.prod (volume.restrict U))) :
    Integrable (fun y => longRate q G y * longRate q (fderiv ℝ φ) y)
      (μ.prod (volume.restrict U)) := by
  obtain ⟨M,hM⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero)
  refine (hg.integrable (by norm_num)).mul_bdd (c := M)
    (long_meas q (hφ.continuous_fderiv one_ne_zero)).aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  exact (long_op (fderiv ℝ φ y.2) hq y.1).trans (hM y.2)

#print axioms long_bilinear
#print axioms long_multiply

end NonLocalLib.Kernel.BondPassage
