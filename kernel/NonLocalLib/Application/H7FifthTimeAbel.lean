module

public import NonLocalLib.Application.H7FifthTimeCone

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Complementary time orders add to one
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}
namespace Interval
namespace Physical


def raw (p : ℝ) (x : ℝ → Pivot) (t : ℝ) :=
  ∫ r in (0:ℝ)..t, kernel p r • x (t-r)

theorem raw_horizontal (p q : ℝ) (x : ℝ → Pivot) (hu : r ∈ Ioc 0 t) :
    (∫ y, tri p q r y • x (t-y) ∂slabTime t) = kernel p r • raw q x (t-r) := by
  have he : (fun y => tri p q r y • x (t-y)) = (Ioi r).indicator
      (fun y => (kernel p r * kernel q (y-r)) • x (t-y)) := by
    funext y
    by_cases h : r < y <;> simp [tri,h]
  unfold slabTime
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_comm,Ioc_inter_Ioi,max_eq_right hu.1.le,← intervalIntegral.integral_of_le hu.2,
    raw,← intervalIntegral.integral_smul]
  have shift := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=t-r)
    (fun y => (kernel p r * kernel q (y-r)) • x (t-y)) r
  rw [zero_add,sub_add_cancel] at shift
  rw [← shift]
  simp only [add_sub_cancel_right,mul_smul,show ∀ z : ℝ, t-(z+r)=t-r-z by intro z; ring]

theorem raw_time (hp : 0 < p) (hq : 0 < q) (he : p+q=1)
    {x : ℝ → Pivot} (hx : Continuous x) (ht : 0 < t) :
    raw p (raw q x) t = betaValue p q • raw 1 x t := by
  let f (r y : ℝ) := tri p q r y • x (t-y)
  have hi : Integrable (Function.uncurry f) ((slabTime t).prod (slabTime t)) := by
    have hc : Continuous (fun y => x (t-y)) := hx.comp (continuous_const.sub continuous_id')
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn hc.continuousOn
    apply ((cone_integral hp hq t).norm.mul_const C).mono'
      ((tri_meas p q).stronglyMeasurable.smul (hc.comp continuous_snd).stronglyMeasurable).aestronglyMeasurable
    have ha : ∀ᵐ z ∂(slabTime t).prod (slabTime t), z.2 ∈ Ioc 0 t :=
      (Measure.quasiMeasurePreserving_snd (μ:=slabTime t) (ν:=slabTime t)).ae
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ha] with z hz
    change ‖tri p q z.1 z.2 • x (t-z.2)‖ ≤ ‖tri p q z.1 z.2‖ * C
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC _ (Ioc_subset_Icc_self hz)) (norm_nonneg _)
  have h : raw p (raw q x) t = ∫ r, ∫ y, f r y ∂slabTime t ∂slabTime t := by
    rw [raw,intervalIntegral.integral_of_le ht.le]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (raw_horizontal p q x hr).symm
  rw [h,integral_integral_swap hi,raw,intervalIntegral.integral_of_le ht.le,← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  simp only [f,integral_smul_const,tri_vertical hy,he,mul_smul]
  exact smul_comm _ _ _

#print axioms raw_time

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
