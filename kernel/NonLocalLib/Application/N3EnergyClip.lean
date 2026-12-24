module

public import NonLocalLib.Application.N3EnergyBody
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Admissibility of a clipped comparison test

For the mixed weak equation on (0,1) with right constraint
layer, clipping at zero and one preserves finite bond energy.
This avoids assuming an a priori supremum bound on the state.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {δ σ : ℝ} {k v z η : ℝ → ℝ}

/-- Truncate a positive-part comparison test at height one. -/
def clip (t : ℝ) := min (1:ℝ) (max 0 t)

theorem clip_nonneg (t : ℝ) : 0 ≤ clip t := le_min zero_le_one (le_max_left _ _)

theorem clip_le (t : ℝ) : clip t ≤ 1 := min_le_left _ _

theorem clip_zero {t : ℝ} : clip t = 0 ↔ t ≤ 0 := by
  constructor
  · intro h
    exact le_of_not_gt fun ht =>
      (lt_min zero_lt_one (ht.trans_le (le_max_right 0 t))).ne h.symm
  · intro h
    simp [clip,max_eq_left h]

theorem clip_mono : Monotone clip :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

theorem clip_contract (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  have a := abs_min_sub_min_le_max (1:ℝ) (max 0 x) 1 (max 0 y)
  have b := abs_max_sub_max_le_max (0:ℝ) x 0 y
  exact a.trans (max_le (by simp) (by simpa using b))

structure EnergyField (δ : ℝ) (k v : ℝ → ℝ) : Prop where
  square : Square v
  finite : FiniteEnergy (body δ) v k δ

structure ZeroTest (δ : ℝ) (k η : ℝ → ℝ) : Prop extends EnergyField δ k η where
  zero : ∀ x ∉ L, η x = 0

def clipped (σ : ℝ) (v z : ℝ → ℝ) := fun x => clip (σ*v x + z x)

theorem clip_inc (σ : ℝ) (v z : ℝ → ℝ) (δ s x : ℝ) :
    |increment (body δ) (clipped σ v z) s x| ≤
      |σ * increment (body δ) v s x + increment (body δ) z s x| := by
  unfold increment
  split
  · exact (clip_contract _ _).trans_eq (congrArg abs (by ring))
  · simp

theorem clipped_test (p : Profile ℝ k) (hd : 0 < δ)
    (vE : EnergyField δ k v) (zE : EnergyField δ k z)
    (zero : ∀ x ∉ L, σ*v x + z x ≤ 0) : ZeroTest δ k (clipped σ v z) := by
  have out (x : ℝ) (hx : x ∉ L) : clipped σ v z x = 0 := clip_zero.mpr (zero _ hx)
  have hm : Measurable (clipped σ v z) := by
    have a := vE.square.measurable
    have b := zE.square.measurable
    unfold clipped clip
    fun_prop
  have sqr : Square (clipped σ v z) := by
    refine ⟨hm,?_⟩
    have i : Integrable ((L).indicator (fun _ => (1:ℝ))) :=
      (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
    refine i.mono' (hm.pow_const (2:ℕ)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ L
    · rw [indicator_of_mem hx]
      exact pow_le_one₀ (clip_nonneg _) (clip_le _)
    rw [indicator_of_notMem hx,out x hx]
    norm_num
  refine ⟨⟨sqr,(finite_iff_gradient (body_meas _) p hd sqr).mpr ?_⟩,out⟩
  have iv := (finite_iff_gradient (body_meas _) p hd vE.square).mp vE.finite
  have iz := (finite_iff_gradient (body_meas _) p hd zE.square).mp zE.finite
  apply ((iv.const_mul σ).add iz).mono
    (gradient_meas (body_meas _) p sqr δ).aestronglyMeasurable
  filter_upwards with t
  rcases t with ⟨s,x⟩
  simp only [Real.norm_eq_abs,Pi.add_apply,gradient,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_left_comm σ,← mul_add,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (clip_inc _ _ _ _ _ _) (Real.sqrt_nonneg _)

#print axioms clipped_test

end NonLocalLib.Application.N3.Mixed
