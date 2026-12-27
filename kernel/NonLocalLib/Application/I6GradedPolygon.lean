module

public import NonLocalLib.Application.I6GradedBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nodal coordinates and the two terms in the tensor energy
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


def point (a b y : ℝ) (u v : F) := u + ((y-a)/(b-a)) • (v-u)

def velocity (a b : ℝ) (u v : F) := (b-a)⁻¹ • (v-u)

def cell (s a b : ℝ) (u v : F) (y : ℝ) :=
  y^(1-2*s) * (‖point a b y u v‖^2 + ‖B.inc (velocity a b u v)‖^2)

def tensor (s Y γ : ℝ) (M : ℕ) (w : ℕ → F) :=
  ∑ k ∈ Finset.range M, ∫ x in level Y γ M k..level Y γ M (k+1),
    B.cell s (level Y γ M k) (level Y γ M (k+1)) (w k) (w (k+1)) x

theorem cell_integrable (hs : s ∈ Ioo (0:ℝ) 1) (a b : ℝ) (u v : F) :
    IntervalIntegrable (B.cell s a b u v) volume a b := by
  have h : IntervalIntegrable (fun r : ℝ => r^(1-2*s)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [hs.2])
  apply h.mul_continuousOn
  have h' : Continuous (fun y => point a b y u v) :=
    continuous_const.add (((continuous_id.sub continuous_const).div_const _).smul continuous_const)
  exact ((h'.norm.pow 2).add continuous_const).continuousOn

theorem series_sub (S : Finset ℕ) (d f : ℕ → ℝ) :
    B.series S f - B.series S d = B.series S (fun i => f i - d i) := by
  simp [series,sub_smul,Finset.sum_sub_distrib]

theorem series_point (S : Finset ℕ) (d f : ℕ → ℝ) (a b y : ℝ) :
    point a b y (B.series S d) (B.series S f) =
      B.series S (fun i => segment a b (d i) (f i) y) := by
  rw [point,B.series_sub]
  unfold series
  rw [Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_smul,← add_smul]
  congr 1
  unfold segment
  ring

theorem series_velocity (S : Finset ℕ) (d f : ℕ → ℝ) (a b : ℝ) :
    velocity a b (B.series S d) (B.series S f) =
      B.series S (fun i => (f i-d i)/(b-a)) := by
  rw [velocity,B.series_sub]
  unfold series
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [smul_smul,div_eq_mul_inv,mul_comm]

theorem series_cell (S : Finset ℕ) (d f : ℕ → ℝ) (s a b y : ℝ) :
    B.cell s a b (B.series S d) (B.series S f) y =
      ∑ i ∈ S, cost s (B.e i) a b (d i) (f i) y := by
  rw [cell,B.series_point,B.series_velocity,B.image_series,B.norm_load,B.norm_series,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  rfl

end Base

end NonLocalLib.Application.I6.Graded
