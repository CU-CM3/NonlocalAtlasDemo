module

public import NonLocalLib.Application.H7SideFubini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise representatives of the primitive and its fractional analogue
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

namespace Reading
variable (A : Reading L T e)

theorem section_formula (u : Pivot) (p : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    (∫ t, integrand p u t x ∂Slide.segment) =
      ∫ t in (0:ℝ)..x, kernel p t * u (x-t) := by
  have he : (fun t => integrand p u t x) =
      (Iio x).indicator (fun t => kernel p t * u (x-t)) := by
    funext t
    simp [integrand,Set.indicator_apply]
  have hs : Iio x ∩ Ioc 0 1 = Ioo 0 x := by
    ext t
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hx.2⟩⟩
  unfold Slide.segment
  rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    hs,← integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le hx.1.le]

theorem read_first (v : H) : ∀ᵐ x ∂Slide.segment,
    A.J (L.S.potential 1 v) x = ∫ y in (0:ℝ)..x, A.J v y := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,A.read_potential one_pos v] with x hx he
  rw [he,section_formula _ _ hx]
  simp only [kernel,sub_self,Real.rpow_zero,one_mul]
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

theorem read_primitive (u : X) : ∀ᵐ x ∂Slide.segment,
    A.J (i u) x = ∫ y in (0:ℝ)..x, A.J (L.d u) y := by
  rw [← L.primitive u]
  exact A.read_first _

theorem read_constant (hp : 0 < p) : ∀ᵐ x ∂Slide.segment,
    A.J (L.S.potential p e) x = x^p/p := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,A.read_potential hp e] with x hx he
  rw [he,section_formula _ _ hx,← kernel_mass hp]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hx.1.le]
  have ho := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving.ae
    (ae_imp_of_ae_restrict A.one)
  have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton x
  filter_upwards [ho,hn] with t ht hn' h
  have hyp : x-t ∈ Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr (lt_of_le_of_ne h.2 hn'),(sub_le_self _ h.1.le).trans hx.2⟩
  simp only [ht hyp,mul_one]

end Reading

end UnitGrid

end NonLocalLib.Application.H7.OneSided
