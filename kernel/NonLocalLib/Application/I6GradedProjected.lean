module

public import NonLocalLib.Application.I6GradedResponse
public import NonLocalLib.Application.I6GradedHorizontal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ritz projection of every horizontal nodal vector
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {B : Base H F}


namespace Base
variable [CompleteSpace H] [CompleteSpace F]
    {U : Submodule ℝ F} [U.HasOrthogonalProjection] {K : ℝ}



theorem Ritz.assembly_le (R : B.Ritz U K)
    (hs : s ∈ Ioo (0:ℝ) 1) (hY : 0 < Y) (hg : 0 < γ) (hM : 0 < M)
    (S : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    B.tensor s Y γ M (fun k => residual U (B.assembly S w k)) ≤
      K^2 * ∑ i ∈ S, B.e i * energySum s (B.e i) Y γ M (w i) := by
  unfold tensor energySum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=S)]
  apply Finset.sum_le_sum
  intro k hk
  have h := R.interval_le S (fun i => w i k) (fun i => w i (k+1)) hs
    (level_range hY hg hM (Finset.mem_range.mp hk).le).1
    (level_strict hY hg hM (Nat.lt_succ_self k)).le
  rw [Finset.mul_sum] at h
  exact h

end Base

namespace Slab

variable (D : Slab B E s Y)

def TensorSpace (γ : ℝ) (M : ℕ) (U : Submodule ℝ F) (V : Submodule ℝ E) : Prop :=
  ∀ w, w M = 0 → (∀ k, w k ∈ U) → D.lift γ M w ∈ V

def projected (U : Submodule ℝ F) [U.HasOrthogonalProjection] (γ : ℝ) (M : ℕ) (w : ℕ → F) :=
  D.lift γ M (fun k => U.starProjection (w k))

variable [CompleteSpace H] [CompleteSpace F]
    {U : Submodule ℝ F} [U.HasOrthogonalProjection] {K : ℝ}


variable {D} {V : Submodule ℝ E}

omit [CompleteSpace H] [CompleteSpace F] in
theorem TensorSpace.contains (T : D.TensorSpace γ M U V) {w : ℕ → F} (hw : w M = 0) :
    D.projected U γ M w ∈ V := by
  apply T
  · rw [hw,map_zero]
  exact fun k => U.starProjection_apply_mem (w k)

theorem projection_error (D : Slab B E s Y) (R : B.Ritz U K) (hg : 0 < γ) (hM : 0 < M)
    {S : Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : ∀ i ∈ S, w i M = 0) :
    ‖D.lift γ M (B.assembly S w) - D.projected U γ M (B.assembly S w)‖^2 ≤
      K^2 * (∑ i ∈ S, B.e i * energySum s (B.e i) Y γ M (w i)) / constant s := by
  unfold projected
  rw [← map_sub,D.norm hg hM _ (by simp only [Pi.sub_apply,B.assembly_top hw,map_zero,sub_self])]
  exact div_le_div_of_nonneg_right (R.assembly_le D.order D.height hg hM S w)
    (constant_pos D.order).le

end Slab

end NonLocalLib.Application.I6.Graded
