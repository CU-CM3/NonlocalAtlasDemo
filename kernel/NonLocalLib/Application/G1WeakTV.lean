module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# G1 · A weak curvature for total-variation denoising

Buades, Coll and Morel (2005), Theorem 2.5, p. 498. For L² images the
test set consists of divergences of compactly supported smooth vector
fields of magnitude at most one. Its support function on the finite
domain gives total variation. The proof works for any such test family
containing zero. It avoids division by a gradient on a flat region.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1WeakTV
open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E)

def scores (x : E) := (fun z => ⟪z,x⟫) '' K
def domain (x : E) := BddAbove (scores K x)
def variation (x : E) := sSup (scores K x)
def objective (u : E) (L : ℝ) (x : E) := variation K x + L * ‖x-u‖^2

/-- Negative L² subgradient of total variation. -/
def curvature (w k : E) : Prop :=
  ∀ v, domain K v → variation K w + ⟪-k,v-w⟫ ≤ variation K v

theorem segment {w v : E} (hw : domain K w) (hv : domain K v)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (zero : (0:E) ∈ K) :
    domain K (w + t • (v-w)) ∧
    variation K (w + t • (v-w)) ≤ (1-t) * variation K w + t * variation K v := by
  have bound (z : ℝ) (hz : z ∈ scores K (w + t • (v-w))) :
      z ≤ (1-t) * variation K w + t * variation K v := by
    obtain ⟨y,hy,rfl⟩ := hz
    have h₁ : ⟪y,w⟫ ≤ variation K w := le_csSup hw (mem_image_of_mem _ hy)
    have h₂ : ⟪y,v⟫ ≤ variation K v := le_csSup hv (mem_image_of_mem _ hy)
    change ⟪y, w + t • (v-w)⟫ ≤ _
    rw [inner_add_right,real_inner_smul_right,inner_sub_right]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left h₂ lo]
  exact ⟨⟨_,fun z hz => bound z hz⟩, csSup_le ⟨_,mem_image_of_mem _ zero⟩ bound⟩

theorem first_variation (u w : E) {L : ℝ} (hL : 0 < L)
    (zero : (0:E) ∈ K) (hw : domain K w)
    (minimum : ∀ v, domain K v → objective K u L w ≤ objective K u L v) :
    curvature K w (-(2*L) • (u-w)) := by
  intro v hv
  rw [neg_smul,neg_neg,real_inner_smul_left]
  by_contra! fail
  let b := variation K w + 2*L * ⟪u-w,v-w⟫ - variation K v
  let d := L*‖v-w‖^2
  have b0 : 0 < b := sub_pos.mpr fail
  have d0 : 0 ≤ d := by unfold d; positivity
  let t := min 1 (b/(d+1))
  have ht : 0 < t := by unfold t; positivity
  have tb : t*(d+1) ≤ b :=
    (le_div_iff₀ (by positivity : 0 < d+1)).mp (min_le_right _ _)
  have neg : t * (b - t*d) > 0 := mul_pos ht (by linarith)
  obtain ⟨hd,ineq⟩ := segment K hw hv ht.le (min_le_left _ _) zero
  have minseg := minimum _ hd
  unfold objective at minseg
  have identity : ‖w + t • (v-w) - u‖^2 =
      ‖w-u‖^2 - 2*t*⟪u-w,v-w⟫ + t^2*‖v-w‖^2 := by
    rw [add_sub_right_comm,norm_add_sq_real,real_inner_smul_right,norm_smul,
      Real.norm_of_nonneg ht.le,mul_pow,← neg_sub u w,inner_neg_left]
    simp only [norm_neg]
    ring
  rw [identity] at minseg
  unfold b d at neg
  linarith only [minseg,ineq,neg]

-- claim: G1-t2-5@2
/-- The weak version of Theorem 2.5. A finite-variation image minimizes
the TV objective exactly when its generalized curvature k realizes the
residual u-w = -(2λ)⁻¹ k. The equivalence includes flat regions. -/
theorem residual (u w : E) {L : ℝ} (hL : 0 < L)
    (zero : (0:E) ∈ K) (hw : domain K w) :
    (∀ v, domain K v → objective K u L w ≤ objective K u L v) ↔
      ∃ k, curvature K w k ∧ u-w = -(2*L)⁻¹ • k := by
  constructor
  · intro minimum
    refine ⟨_,first_variation K u w hL zero hw minimum,?_⟩
    rw [neg_smul,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ (by positivity : 2*L ≠ 0)]
  rintro ⟨k,c,eq⟩ v hv
  have sub := c v hv
  have flux : -k = (2*L) • (u-w) := by
    rw [eq, neg_smul,smul_neg,smul_inv_smul₀ (by positivity : 2*L ≠ 0)]
  rw [flux,real_inner_smul_left] at sub
  have identity : ‖v-u‖^2 = ‖v-w‖^2 - 2*⟪u-w,v-w⟫ + ‖w-u‖^2 := by
    conv_lhs => rw [← sub_add_sub_cancel v w u, norm_add_sq_real]
    rw [real_inner_comm (v-w),← neg_sub u w,inner_neg_right,norm_neg]
    ring
  unfold objective
  rw [identity]
  linarith only [sub,mul_nonneg hL.le (sq_nonneg ‖v-w‖)]

#print axioms residual

end NonLocalLib.Application.G1WeakTV
