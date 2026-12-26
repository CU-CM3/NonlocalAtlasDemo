module

public import NonLocalLib.Application.F5SlabMonotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, thin strip volume by packing translated copies
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def belt (x e : X) (r δ : ℝ) := closedBall x r ∩ {y | |height x e y| ≤ δ*r}

theorem belt_meas (x e : X) (r δ : ℝ) : MeasurableSet (belt x e r δ) :=
  measurableSet_closedBall.inter
    (isClosed_le (height_smooth x e).continuous.abs continuous_const).measurableSet

theorem belt_fin (x e : X) (r δ : ℝ) : vol (belt x e r δ) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_left (isCompact_closedBall _ _).measure_lt_top.ne

theorem height_shift (hu : ‖e‖ = 1) (x y : X) (a : ℝ) :
    height x e (y-a • e) = height x e y - a := by
  rw [height,height,sub_right_comm,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu,one_pow,mul_one]

theorem belt_volume {k : ℕ} (hu : ‖e‖ = 1) (hr : 0 < r)
    (hd : 0 < δ) (hs : (k:ℝ)*(3*δ) ≤ 1) (x : X) :
    k*volume.real (belt x e r δ) ≤ (2*r)^n * unitVolume n := by
  let T (i : Fin k) (y : X) := y - (i.val*(3*δ*r)) • e
  let S (i : Fin k) := T i ⁻¹' belt x e r δ
  have hp (i : Fin k) : MeasurePreserving (T i) vol vol := measurePreserving_sub_right vol _
  have hdj (i j : Fin k) (hij : i < j) : Disjoint (S i) (S j) := by
    rw [disjoint_left]
    intro y hy hz
    have h₁ : |height x e (T i y)| ≤ δ*r := hy.2
    have h₂ : |height x e (T j y)| ≤ δ*r := hz.2
    unfold T at h₁ h₂
    rw [height_shift hu] at h₁ h₂
    have hin : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1,mul_pos hd hr,
      mul_le_mul_of_nonneg_right hin (mul_pos hd hr).le]
  have hd' : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (hdj i j) (fun h => (hdj j i h).symm)
  have hs' : (⋃ i, S i) ⊆ closedBall x (2*r) := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    have h₁ := mem_closedBall.mp (show T i y ∈ closedBall x r from hi.1)
    have h₂ := dist_triangle y (T i y) x
    rw [dist_eq_norm y (T i y)] at h₂
    unfold T at h₁ h₂
    rw [sub_sub_cancel,norm_smul_of_nonneg (by positivity),hu,mul_one] at h₂
    have hh : (i.val:ℝ) ≤ k := by exact_mod_cast i.isLt.le
    rw [mem_closedBall]
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ 3*δ*r by positivity),
      mul_le_mul_of_nonneg_right hs hr.le]
  have hh := measureReal_mono (μ:=vol) hs' (isCompact_closedBall _ _).measure_lt_top.ne
  have hF (i : Fin k) : vol (S i) ≠ ⊤ := measure_ne_top_of_subset
    ((subset_iUnion S i).trans hs') (isCompact_closedBall _ _).measure_lt_top.ne
  have hE (i : Fin k) : volume.real (S i) = volume.real (belt x e r δ) :=
    (hp i).measureReal_preimage (belt_meas _ _ _ _).nullMeasurableSet
  rw [disk_volume x (by positivity),measureReal_iUnion_fintype hd'
    (fun i => (belt_meas _ _ _ _).preimage (hp i).measurable) hF] at hh
  simpa [hE] using hh

#print axioms belt_volume

end NonLocalLib.Application.F5.ClassicalArea
