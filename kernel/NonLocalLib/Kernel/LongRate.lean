module
public import NonLocalLib.Kernel.BulkSwap
public import NonLocalLib.Kernel.ElasticPair
public import NonLocalLib.Kernel.DirEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The longitudinal reading of a square-integrable strain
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

def longRate (q : Body d) (G : Body d → Body d →L[ℝ] Body d) (y : Pair d) :=
  ⟪G y.2 (direction q y.1),direction q y.1⟫

theorem long_meas (q : Body d) (hg : Continuous G) : Measurable (longRate q G) := by
  borelize (Body d →L[ℝ] Body d)
  have h : Continuous (fun p : Body d × (Body d →L[ℝ] Body d) => ⟪p.2 p.1,p.1⟫) := by fun_prop
  exact dir_eval q hg.measurable h.measurable

theorem long_mem [NeZero d] {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (Body d))
    (hg : IntegrableOn G U) (hm : strainMass B U G < ∞) (hj : Measurable J)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, 0 ≤ J r) (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ≤ K)
    (hr : 0 < radialMass d J) (hC : 0 ≤ C) (hq : ‖q‖ = 1) :
    MemLp (longRate q G) 2 ((bondMeasure d C J).prod (volume.restrict U)) := by
  let := weight_finite d hC ((hp 0 ⟨le_rfl,zero_lt_one⟩).trans (hJ _ ⟨le_rfl,zero_lt_one⟩)) hJ
  borelize (Body d →L[ℝ] Body d)
  have hc : Continuous (fun p : Body d × (Body d →L[ℝ] Body d) => ⟪p.2 p.1,p.1⟫) := by fun_prop
  have hh : AEMeasurable (longRate q G) ((bondMeasure d C J).prod (volume.restrict U)) :=
    dir_eval_ae q hg.aemeasurable hc.measurable
  refine (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr
    ⟨(hh.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _),
    lintegral_prod _ (hh.pow_const 2).ennreal_ofReal]
  exact (bulk_strain B hg hj hp hJ hr hC hq).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm)

#print axioms long_meas
#print axioms long_mem

end NonLocalLib.Kernel.BondPassage
