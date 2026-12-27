module

public import NonLocalLib.Application.I6GradedProjected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total approximation cost for any finite set of frequencies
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

namespace Slab
variable (D : Slab B E s Y)


def scaled (d : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (i k : ℕ) := d i * w i k

variable [CompleteSpace H] [CompleteSpace E]

theorem separated_error (hg : 0 < γ) (hM : 0 < M) (d : ℕ → ℝ)
    {S : Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : ∀ i ∈ S, w i M = 0) :
    ‖D.J.adjoint (B.load S d) - D.lift γ M (B.assembly S (scaled d w))‖^2 =
      ∑ i ∈ S, (d i)^2 * defect s (B.e i) Y γ M (w i) := by
  have h0 : B.assembly S (scaled d w) M = 0 :=
    B.assembly_top fun i hi => by simp only [scaled,hw i hi,mul_zero]
  rw [norm_sub_sq_real,D.load_norm,D.J.adjoint_inner_left,D.bottom hg hM _ h0,
    D.norm hg hM _ h0,B.assembly_trace,B.assembly_energy D.order,B.load_inner,
    Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [B.coeff_load,ite_eq_left hi]
  unfold scaled defect
  rw [energy_scale]
  ring

variable [CompleteSpace F] {U : Submodule ℝ F} [U.HasOrthogonalProjection] {L : ℝ}

omit [CompleteSpace E] in
theorem separated_projection (R : B.Ritz U (L/(M:ℝ))) (hg : 0 < γ) (hM : 0 < M)
    (d : ℕ → ℝ) {S : Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : ∀ i ∈ S, w i M = 0) :
    ‖D.lift γ M (B.assembly S (scaled d w)) - D.projected U γ M (B.assembly S (scaled d w))‖^2 ≤
      ∑ i ∈ S, (d i)^2 * (L^2/(M:ℝ)^2 * (B.e i *
        (energySum s (B.e i) Y γ M (w i) / constant s))) := by
  have h0 : ∀ i ∈ S, scaled d w i M = 0 := fun i hi => by simp only [scaled,hw i hi,mul_zero]
  apply (D.projection_error R hg hM h0).trans_eq
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  unfold scaled
  rw [energy_scale]
  ring

theorem finite_error (R : B.Ritz U (L/(M:ℝ))) (hg : 0 < γ) (hM : 0 < M)
    (d : ℕ → ℝ) {S : Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : ∀ i ∈ S, w i M = 0) :
    ‖D.J.adjoint (B.load S d) - D.projected U γ M (B.assembly S (scaled d w))‖^2 ≤
      2 * ∑ i ∈ S, (d i)^2 * fullCost s (B.e i) Y γ (L^2) M (w i) := by
  let u := D.J.adjoint (B.load S d)
  let v := D.lift γ M (B.assembly S (scaled d w))
  let z := D.projected U γ M (B.assembly S (scaled d w))
  have h : ‖u-z‖^2 ≤ 2 * (‖u-v‖^2 + ‖v-z‖^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub u v z) 2).trans
    nlinarith only [sq_nonneg (‖u-v‖ - ‖v-z‖)]
  unfold u v z at h
  rw [D.separated_error hg hM d hw] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (add_le_add_right (D.separated_projection R hg hM d hw) _).trans_eq
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (mul_add _ _ _).symm

end Slab

end NonLocalLib.Application.I6.Graded
