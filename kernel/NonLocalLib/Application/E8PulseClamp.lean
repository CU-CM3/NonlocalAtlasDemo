module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseRealize
public import NonLocalLib.Application.E8BoundaryClip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Monotone bounded-range approximations of the inverse pressure
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

theorem clip_zero (k : ℕ) : clip k 0 = 0 := clip_eq (by simp)

theorem clip_one (k : ℕ) : LipschitzWith 1 (clip k) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using clip_lip k x y

theorem clip_mono (k : ℕ) : Monotone (clip k) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

def truncate (k : ℕ) (a : ℝ) := sinh (clip k a)

theorem zero (k : ℕ) : truncate k 0 = 0 := by rw [truncate,clip_zero,Real.sinh_zero]

theorem bounded_lip (k : ℕ) : ∃ L, LipschitzWith L (truncate k) := by
  have hc : ContDiffOn ℝ 1 sinh (Icc (-(k:ℝ)) k) := Real.contDiff_sinh.contDiffOn
  obtain ⟨L,hL⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨L,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  apply (hL.dist_le_mul _ (abs_le.mp (clip_bound k x)) _ (abs_le.mp (clip_bound k y))).trans
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  simpa only [Real.dist_eq] using clip_lip k x y

def factor (k : ℕ) := (bounded_lip k).choose

theorem lip (k : ℕ) : LipschitzWith (factor k) (truncate k) := (bounded_lip k).choose_spec

theorem order (k : ℕ) : Ordered (truncate k) := by
  have h : Monotone (truncate k) := Real.sinh_strictMono.monotone.comp (clip_mono k)
  intro x y
  rw [Real.inner_apply]
  rcases le_total x y with he|he
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he) (sub_nonpos.mpr (h he))
  · exact mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (h he))

theorem scalar (k : ℕ) (a b : ℝ) :
    0 ≤ (a-clip k a)*(truncate k a-truncate k b) := by
  rcases lt_or_ge a (-(k:ℝ)) with h|h
  · have he : clip k a = -(k:ℝ) := by
      rw [clip,max_eq_left h.le,min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.le.trans_eq he.symm))
    exact sub_nonpos.mpr (Real.sinh_le_sinh.mpr (he.trans_le (abs_le.mp (clip_bound k b)).1))
  rcases le_or_gt a (k:ℝ) with h'|h'
  · rw [clip_eq (abs_le.mpr ⟨h,h'⟩),sub_self,zero_mul]
  · have he : clip k a = (k:ℝ) := min_eq_left (h'.le.trans (le_max_right _ _))
    exact mul_nonneg (sub_nonneg.mpr (he.trans_le h'.le)) (sub_nonneg.mpr
      (Real.sinh_le_sinh.mpr ((abs_le.mp (clip_bound k b)).2.trans_eq he.symm)))

end NonLocalLib.Application.E8.Pulse
