module

public import NonlocalKernel.MinimumNorm
public import Applications.N5Weights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N5 · Linear constraints and the optimizer in equation (2.5)

Model of the indexed extraction for CMAME 343 (2019), p. 154,
equations (2.2), (2.4), (2.5), DOI 10.1016/j.cma.2018.08.016.
The archived journal PDF was not rehashed. For separate comparison:
https://arxiv.org/abs/1801.04488v1 (2018), PDF pp. 5–6.
We use rows indexed by constraints and columns indexed by nodes, as
required by Bω = g. The model explains the sign of the multiplier in
the saddle system and tests the formula on the actual disk construction.
-/

@[expose] public section
noncomputable section
namespace Applications.N5MinimumNorm
open Matrix MeasureTheory NonlocalKernel NonlocalKernel.MinimumNorm NonlocalKernel.Quadrature

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]

def samples (p : ι → X → ℝ) (x : κ → X) : Matrix ι κ ℝ :=
  Matrix.of fun i j => p i (x j)

def moments (p : ι → X → ℝ) (μ : Measure X) : ι → ℝ :=
  fun i => ∫ z, p i z ∂μ

omit [Fintype ι] in
theorem constraints (p : ι → X → ℝ) (x : κ → X) (μ : Measure X) (v : κ → ℝ) :
    samples p x *ᵥ v = moments p μ ↔
      ∀ i, eval Finset.univ v (p i ∘ x) = ∫ z, p i z ∂μ := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [mulVec, dotProduct_comm]
  rfl

/-- Matrix feasibility enforces all linear combinations of tests, with
the right-hand side taken as the actual integral. -/
theorem span_exact (p : ι → X → ℝ) (x : κ → X) (μ : Measure X)
    (hp : ∀ i, Integrable (p i) μ) {w : κ → ℝ} (hw : samples p x *ᵥ w = moments p μ)
    (c : ι → ℝ) :
    eval Finset.univ w (fun j => ∑ i, c i * p i (x j)) =
      ∫ z, ∑ i, c i * p i z ∂μ := by
  have he : (fun j => ∑ i, c i * p i (x j)) = (samples p x)ᵀ *ᵥ c := by
    funext j
    rw [mulVec, dotProduct_comm]
    rfl
  rw [he, exact_span hw, integral_finsetSum _ (fun i _ => (hp i).const_mul _)]
  simp only [moments, dotProduct, integral_const_mul]

-- claim: N5-Eq2.5@1
/-- Independent derivation of the indexed full-row-rank formula. For
integrable test functions at finitely many nodes with independent
sample rows, the inverse exists, the weights solve the saddle system,
reproduce every moment and uniquely minimize the sum of squares.
The exact cost gap is the squared distance to this optimizer. The
journal extraction was used without rehashing that PDF. The 2018
preprint was checked separately. No uniform placement bound follows. -/
theorem minimum_norm_formula [DecidableEq ι]
    (p : ι → X → ℝ) (x : κ → X) (μ : Measure X) (hp : ∀ i, Integrable (p i) μ)
    (hB : LinearIndependent ℝ (samples p x).row) :
    let B := samples p x
    let g := moments p μ
    let w := Bᵀ *ᵥ (B * Bᵀ)⁻¹ *ᵥ g
    let multiplier := -((B * Bᵀ)⁻¹ *ᵥ g)
    IsUnit (B * Bᵀ).det ∧
    w + Bᵀ *ᵥ multiplier = 0 ∧ B *ᵥ w = g ∧
    (∀ i, eval Finset.univ w (p i ∘ x) = ∫ z, p i z ∂μ) ∧
    (∀ c : ι → ℝ, eval Finset.univ w (fun j => ∑ i, c i * p i (x j)) =
      ∫ z, ∑ i, c i * p i z ∂μ) ∧
    (∀ v, B *ᵥ v = g → cost v = cost w + cost (v-w)) ∧
    (∀ v, IsMinimum B g v ↔ v = w) := by
  let B := samples p x
  let g := moments p μ
  have hu := gram_solve hB g
  have hw := isMinimum_weights hB g
  refine ⟨gram_invertible hB, ?_, hw.1, (constraints p x μ _).mp hw.1,
    span_exact p x μ hp hw.1, fun _ hv => cost_gap hu hv, fun v => ⟨fun h => h.unique hw, ?_⟩⟩
  · rw [mulVec_neg, add_neg_cancel]
  · intro h
    exact h.symm ▸ hw

section Disk
open N5 N5Weights

/-- Independent rows for the two coincident reproduction families
in the constant-kernel affine example. -/
def basis : Fin 3 → ℂ → ℝ :=
  ![affine 1 0 0, affine 0 1 0, affine 0 0 1]

def diskMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  samples basis (index (nodes (height t)))

def diskData : Fin 3 → ℝ := moments basis (volume.restrict disk)

lemma synthesis (t : ℝ) (c : Fin 3 → ℝ) (j : Fin 3) :
    ((diskMatrix t)ᵀ *ᵥ c) j =
      affine (c 0) (c 1) (c 2) (index (nodes (height t)) j) := by
  simp [diskMatrix, samples, basis, mulVec, dotProduct, Fin.sum_univ_three, affine]
  ring

lemma disk_independent {t : ℝ} (ht : 1 < t) :
    LinearIndependent ℝ (diskMatrix t).row := by
  apply vecMul_injective_iff.mp
  intro a b h
  have he : (diskMatrix t)ᵀ *ᵥ (a-b) = 0 := by
    rw [mulVec_sub, mulVec_transpose, mulVec_transpose, sub_eq_zero]
    exact h
  have hz (j : Fin 3) := (synthesis t (a-b) j).symm.trans (congrFun he j)
  have ha := (valid_nodes (height_bounds ht).1 (height_bounds ht).2).2.2.2
    _ _ _ (hz 0) (hz 1) (hz 2)
  apply sub_eq_zero.mp
  funext j
  fin_cases j
  · exact ha.1
  · exact ha.2.1
  · exact ha.2.2

/-- The inverse Gram formula gives precisely the signed weights already
computed from the disk moments, for every t > 1. -/
theorem disk_weights {t : ℝ} (ht : 1 < t) :
    NonlocalKernel.MinimumNorm.weights (diskMatrix t) diskData = index (N5.weights t) := by
  have hi := disk_independent ht
  apply mulVec_injective_of_isUnit (linearIndependent_row_iff_isUnit.mp hi)
  rw [(isMinimum_weights hi _).1]
  symm
  apply (constraints basis _ _ _).mpr
  intro i
  rw [eval_eq_sample]
  fin_cases i
  · exact feasible ht 1 0 0
  · exact feasible ht 0 1 0
  · exact feasible ht 0 0 1

/-- The coefficient direction (-1,0,4) gives a quantitative obstruction
to a uniform lower bound even though every Gram matrix is invertible. -/
theorem disk_conditioning {t σ : ℝ} (ht : 1 < t)
    (hσ : ∀ c, σ * MinimumNorm.cost c ≤ MinimumNorm.cost ((diskMatrix t)ᵀ *ᵥ c)) :
    σ ≤ 1 / (17 * t ^ 2) := by
  have ht0 : 0 < t := by linarith
  let c : Fin 3 → ℝ := ![-1,0,4]
  have h := hσ c
  norm_num [MinimumNorm.cost, Fin.sum_univ_three, synthesis, affine, c, index, nodes] at h
  have hmid : -1 + 4 * height t = t⁻¹ := by
    unfold height
    field_simp
    ring
  rw [hmid] at h
  field_simp at h ⊢
  linarith

end Disk

#print axioms minimum_norm_formula
#print axioms disk_weights
#print axioms disk_conditioning

end Applications.N5MinimumNorm
