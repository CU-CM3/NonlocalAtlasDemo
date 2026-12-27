module

public import NonLocalLib.Application.H7SideLocalSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell averages and the variance identity for square integrable representatives
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ b₀ x y : ℝ}
namespace UnitGrid

structure Cell (h : ℝ) where
  lo : ℝ
  hi : ℝ
  first : 0 ≤ lo
  last : hi ≤ 1
  width : hi-lo = h
  lt : lo < hi

namespace Cell
variable (C : Cell h)

def set := Ioc C.lo C.hi

theorem subset : C.set ⊆ Ioc 0 1 := Ioc_subset_Ioc C.first C.last

theorem actual : Slide.segment.restrict C.set = volume.restrict C.set :=
  Measure.restrict_restrict_of_subset C.subset

theorem local_int (u : Pivot) :
    IntervalIntegrable (fun x => u x) volume C.lo C.hi :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le C.lt.le).mpr
    ((integrable u).mono_measure (Measure.restrict_mono_set _ C.subset))

theorem local_sq (u : Pivot) :
    IntervalIntegrable (fun x => u x ^ 2) volume C.lo C.hi :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le C.lt.le).mpr
    ((squared u).mono_measure (Measure.restrict_mono_set _ C.subset))

theorem osc_int (u : Pivot) (y : ℝ) :
    IntervalIntegrable (fun x => (y-u x)^2) volume C.lo C.hi := by
  simp_rw [sub_sq]
  exact ((intervalIntegrable_const.sub ((C.local_int u).const_mul _))).add (C.local_sq u)

theorem expand (u : Pivot) (y : ℝ) :
    (∫ x in C.lo..C.hi, (y-u x)^2) =
      h*y^2-2*y*(∫ x in C.lo..C.hi, u x)+(∫ x in C.lo..C.hi, u x ^ 2) := by
  simp_rw [sub_sq]
  rw [intervalIntegral.integral_add
    (intervalIntegrable_const.sub ((C.local_int u).const_mul _)) (C.local_sq u),
    intervalIntegral.integral_sub intervalIntegrable_const ((C.local_int u).const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,C.width,intervalIntegral.integral_const_mul]

theorem variance (u : Pivot) {y : ℝ} (he : (∫ x in C.lo..C.hi, u x) = h*y) (z : ℝ) :
    h*(z-y)^2 ≤ ∫ x in C.lo..C.hi, (z-u x)^2 := by
  have hn := intervalIntegral.integral_nonneg (μ:=volume) C.lt.le
    (f:=fun x => (y-u x)^2) (fun _ _ => sq_nonneg _)
  rw [C.expand,he] at hn ⊢
  linarith only [hn]

end Cell

end UnitGrid

end NonLocalLib.Application.H7.OneSided
