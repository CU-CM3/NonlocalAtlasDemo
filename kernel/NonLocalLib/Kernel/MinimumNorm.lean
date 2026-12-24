module

public import NonLocalLib.Kernel.Quadrature
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-!
# Minimum-norm cubature under linear moment constraints

Each row of B is a test function evaluated at the nodes, and g is its
vector of exact moments. A certificate solves the row Gram system.
Feasibility alone suffices for existence and uniqueness of the weights,
even with redundant rows. A direct inverse formula requires independent
rows. A quantitative lower bound on the row synthesis map gives stability.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.MinimumNorm
open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def cost (w : κ → ℝ) : ℝ := ∑ j, w j ^ 2

theorem cost_eq_dot (w : κ → ℝ) : cost w = w ⬝ᵥ w := by
  simp only [cost, sq, dotProduct]

theorem cost_nonneg (w : κ → ℝ) : 0 ≤ cost w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cost_eq_zero {w : κ → ℝ} : cost w = 0 ↔ w = 0 := by
  rw [cost_eq_dot, dotProduct_self_eq_zero]

def IsMinimum (B : Matrix ι κ ℝ) (g : ι → ℝ) (w : κ → ℝ) : Prop :=
  B *ᵥ w = g ∧ ∀ v, B *ᵥ v = g → cost w ≤ cost v

variable {B : Matrix ι κ ℝ} {g u : ι → ℝ} {w v : κ → ℝ}

/-- The normal equations are solvable exactly on the feasible moment
vectors. Their range is unchanged if the rows are dependent. -/
theorem gram_feasible :
    (∃ u, (B * Bᵀ) *ᵥ u = g) ↔ ∃ v, B *ᵥ v = g := by
  have h : LinearMap.range (B * Bᵀ).mulVecLin = LinearMap.range B.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [finrank_range_mulVecLin, finrank_range_mulVecLin, rank_self_mul_transpose]
  change g ∈ LinearMap.range (B * Bᵀ).mulVecLin ↔ g ∈ LinearMap.range B.mulVecLin
  exact h ▸ Iff.rfl

/-- Exact cost gap, valid for every Gram-system solution. -/
theorem cost_gap (hu : (B * Bᵀ) *ᵥ u = g) (hv : B *ᵥ v = g) :
    cost v = cost (Bᵀ *ᵥ u) + cost (v - Bᵀ *ᵥ u) := by
  have h : v ⬝ᵥ (Bᵀ *ᵥ u) = (Bᵀ *ᵥ u) ⬝ᵥ (Bᵀ *ᵥ u) := by
    rw [dotProduct_transpose_mulVec, dotProduct_transpose_mulVec, mulVec_mulVec, hu, hv]
  rw [cost_eq_dot, cost_eq_dot, cost_eq_dot, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_comm (Bᵀ *ᵥ u) v, h]
  ring

/-- The optimizer is unique, even if its multiplier is not. -/
theorem certificate (hu : (B * Bᵀ) *ᵥ u = g) :
    IsMinimum B g (Bᵀ *ᵥ u) ∧ ∀ w, IsMinimum B g w → w = Bᵀ *ᵥ u := by
  have hw : B *ᵥ Bᵀ *ᵥ u = g := by rw [mulVec_mulVec, hu]
  constructor
  · exact ⟨hw, fun v hv => (le_add_of_nonneg_right (cost_nonneg _)).trans_eq
      (cost_gap hu hv).symm⟩
  · intro w h
    have he := h.2 _ hw
    rw [cost_gap hu h.1, add_le_iff_nonpos_right] at he
    exact sub_eq_zero.mp (cost_eq_zero.mp (le_antisymm he (cost_nonneg _)))

theorem exists_unique (hf : ∃ v, B *ᵥ v = g) : ∃! w, IsMinimum B g w := by
  obtain ⟨u, hu⟩ := gram_feasible.mpr hf
  exact ⟨_, certificate hu⟩

theorem IsMinimum.gram (hw : IsMinimum B g w) :
    ∃ u, (B * Bᵀ) *ᵥ u = g ∧ w = Bᵀ *ᵥ u := by
  obtain ⟨u, hu⟩ := gram_feasible.mpr ⟨w, hw.1⟩
  exact ⟨u, hu, (certificate hu).2 _ hw⟩

theorem IsMinimum.unique (hw : IsMinimum B g w) (hv : IsMinimum B g v) : w = v :=
  (exists_unique ⟨w, hw.1⟩).unique hw hv

/-- Reproduction holds throughout the row span, including dependent tests. -/
theorem exact_span (hw : B *ᵥ w = g) (c : ι → ℝ) :
    Quadrature.eval Finset.univ w (Bᵀ *ᵥ c) = c ⬝ᵥ g := by
  change w ⬝ᵥ (Bᵀ *ᵥ c) = _
  rw [dotProduct_transpose_mulVec, hw]

/-- A positive lower bound controls the optimizer by its data. The
square of the smallest singular value can be used for σ. -/
theorem IsMinimum.cost_bound (hw : IsMinimum B g w) {σ : ℝ} (hσ : 0 < σ)
    (hB : ∀ y, σ * cost y ≤ cost (Bᵀ *ᵥ y)) :
    σ * cost w ≤ cost g := by
  obtain ⟨y, hy, rfl⟩ := hw.gram
  have he : cost (Bᵀ *ᵥ y) = y ⬝ᵥ g := by
    rw [cost_eq_dot, dotProduct_transpose_mulVec, mulVec_mulVec, hy]
  have hc : cost (Bᵀ *ᵥ y) ^ 2 ≤ cost y * cost g := by
    rw [he]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y g
  rcases (cost_nonneg (Bᵀ *ᵥ y)).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact cost_nonneg _
  · apply (mul_le_mul_iff_left₀ hp).mp
    calc
      _ = σ * cost (Bᵀ *ᵥ y) ^ 2 := by ring
      _ ≤ σ * (cost y * cost g) := mul_le_mul_of_nonneg_left hc hσ.le
      _ = cost g * (σ * cost y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB _) (cost_nonneg g)

/-- The absolute weights are controlled without assuming their signs. -/
theorem IsMinimum.variation_bound (hw : IsMinimum B g w) {σ M : ℝ}
    (hσ : 0 < σ) (hB : ∀ y, σ * cost y ≤ cost (Bᵀ *ᵥ y))
    (hM : 0 ≤ M) (hg : Fintype.card κ * cost g ≤ σ * M ^ 2) :
    Quadrature.variation Finset.univ w ≤ M := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |w i|)
  simp only [sq_abs, Finset.card_univ] at h
  apply le_of_sq_le_sq (h.trans ?_) hM
  apply (mul_le_mul_iff_right₀ hσ).mp
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hw.cost_bound hσ hB) (Nat.cast_nonneg _)).trans hg

/-- Adding redundant rows or changing the row basis leaves minimizers
unchanged whenever the transformation of the moment vector is injective. -/
theorem transform_iff {ρ : Type*} {T : Matrix ρ ι ℝ} (hT : Function.Injective T.mulVec) :
    IsMinimum (T * B) (T *ᵥ g) w ↔ IsMinimum B g w := by
  have he (v : κ → ℝ) : (T * B) *ᵥ v = T *ᵥ g ↔ B *ᵥ v = g := by
    rw [← mulVec_mulVec]
    exact hT.eq_iff
  simp only [IsMinimum, he]

/-- A quantitative lower bound also gives row independence. -/
theorem independent_of_lower {σ : ℝ} (hσ : 0 < σ)
    (hB : ∀ y, σ * cost y ≤ cost (Bᵀ *ᵥ y)) :
    LinearIndependent ℝ B.row := by
  apply vecMul_injective_iff.mp
  intro a b h
  dsimp only at h
  have he : Bᵀ *ᵥ (a-b) = 0 := by
    rw [mulVec_sub, mulVec_transpose, mulVec_transpose, h, sub_self]
  have hp := hB (a-b)
  rw [he, cost_eq_zero.mpr rfl] at hp
  exact sub_eq_zero.mp (cost_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hp hσ) (cost_nonneg _)))

section Independent
variable [DecidableEq ι]

/-- Independent rows make the row Gram matrix invertible. -/
theorem gram_invertible (hB : LinearIndependent ℝ B.row) :
    IsUnit (B * Bᵀ).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro a b h
  have he : (B * Bᵀ) *ᵥ (a-b) = 0 := by rw [mulVec_sub, h, sub_self]
  have hz : Bᵀ *ᵥ (a-b) = 0 := by
    rw [← dotProduct_self_eq_zero, dotProduct_transpose_mulVec, mulVec_mulVec, he,
      dotProduct_zero]
  rw [mulVec_sub, sub_eq_zero, mulVec_transpose, mulVec_transpose] at hz
  exact vecMul_injective_iff.mpr hB hz

/-- Direct formula. Use the certificate theorem on dependent rows. -/
def weights (B : Matrix ι κ ℝ) (g : ι → ℝ) : κ → ℝ :=
  Bᵀ *ᵥ (B * Bᵀ)⁻¹ *ᵥ g

theorem gram_solve (hB : LinearIndependent ℝ B.row) (g : ι → ℝ) :
    (B * Bᵀ) *ᵥ (B * Bᵀ)⁻¹ *ᵥ g = g := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (gram_invertible hB), one_mulVec]

theorem isMinimum_weights (hB : LinearIndependent ℝ B.row) (g : ι → ℝ) :
    IsMinimum B g (weights B g) :=
  (certificate (gram_solve hB g)).1

theorem weights_sub (B : Matrix ι κ ℝ) (g h : ι → ℝ) :
    weights B g - weights B h = weights B (g-h) := by
  simp only [weights, mulVec_sub]

/-- A change in moment values is amplified at most by the reciprocal
lower singular-value bound. -/
theorem weights_perturbation (hB : LinearIndependent ℝ B.row) (g h : ι → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hs : ∀ y, σ * cost y ≤ cost (Bᵀ *ᵥ y)) :
    σ * cost (weights B g - weights B h) ≤ cost (g-h) := by
  rw [weights_sub]
  exact (isMinimum_weights hB _).cost_bound hσ hs

/-- The inverse formula is invariant under invertible linear changes of
the constraint basis, with the moment data transformed in the same way. -/
theorem weights_transform (hB : LinearIndependent ℝ B.row)
    {T : Matrix ι ι ℝ} (hT : IsUnit T) (g : ι → ℝ) :
    weights (T * B) (T *ᵥ g) = weights B g := by
  have hi : LinearIndependent ℝ (T * B).row := by
    apply vecMul_injective_iff.mp
    intro a b h
    dsimp only at h
    rw [← vecMul_vecMul, ← vecMul_vecMul] at h
    exact vecMul_injective_of_isUnit hT (vecMul_injective_iff.mpr hB h)
  exact ((transform_iff (mulVec_injective_of_isUnit hT)).mp
    (isMinimum_weights hi _)).unique (isMinimum_weights hB g)

end Independent
end NonLocalLib.Kernel.MinimumNorm
