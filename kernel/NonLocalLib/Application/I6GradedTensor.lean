module

public import NonLocalLib.Application.I6GradedPolygon
public import NonLocalLib.Application.I6GradedLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite tensors and the exact diagonalization of their energy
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

namespace Base
variable (B : Base H F)


def assembly (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (k : ℕ) :=
  B.series S (fun i => w i k)

theorem assembly_top {S : Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : ∀ i ∈ S, w i M = 0) :
    B.assembly S w M = 0 := by
  unfold assembly series
  exact Finset.sum_eq_zero fun i hi => by simp only [hw i hi,zero_smul]

theorem assembly_trace (S : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    B.inc (B.assembly S w 0) = B.load S (fun i => w i 0) :=
  B.image_series _ _

theorem assembly_energy (hs : s ∈ Ioo (0:ℝ) 1) (Y γ : ℝ) (M : ℕ)
    (S : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    B.tensor s Y γ M (B.assembly S w) =
      ∑ i ∈ S, energySum s (B.e i) Y γ M (w i) := by
  unfold energySum tensor
  rw [Finset.sum_comm (s:=S)]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [assembly,B.series_cell]
  exact intervalIntegral.integral_finsetSum (fun i _ => work_integrable hs (B.e i)
    (level Y γ M k) (level Y γ M (k+1)) (w i k) (w i (k+1)))

theorem pairing_upper (hs : s ∈ Ioo (0:ℝ) 1) (hY : 0 < Y)
    (hg : 0 < γ) (hM : 0 < M) (f : H)
    {S : Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : ∀ i ∈ S, w i M = 0) :
    2 * ⟪f,B.inc (B.assembly S w 0)⟫ - B.tensor s Y γ M (B.assembly S w) / constant s ≤
      ∑ i ∈ S, ⟪B.basis i,f⟫^2 * value s (B.e i) Y 0 := by
  rw [B.assembly_energy hs,B.assembly_trace,B.load_inner,Finset.mul_sum,Finset.sum_div,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm (w i 0),← mul_assoc]
  exact scalar_trace hs (B.e_pos i) hY hg hM _ (hw i hi)

end Base

theorem work_scale (s m a b u v r : ℝ) :
    work s m a b (r*u) (r*v) = r^2 * work s m a b u v := by
  rw [work,work,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  unfold cost segment
  ring

theorem energy_scale (s m Y γ : ℝ) (M : ℕ) (w : ℕ → ℝ) (r : ℝ) :
    energySum s m Y γ M (fun i => r*w i) = r^2 * energySum s m Y γ M w := by
  simp only [energySum,layerWork,work_scale,Finset.mul_sum]


end NonLocalLib.Application.I6.Graded
