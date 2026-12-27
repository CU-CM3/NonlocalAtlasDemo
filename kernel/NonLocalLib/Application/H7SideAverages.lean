module

public import NonLocalLib.Application.H7SideLocalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal projection to cell means on a physical partition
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
open NonLocalLib.Kernel.Optimality
open NonLocalLib.Application.I6.Graded.Cylinder

structure Uniform (ι : Type*) (h : ℝ) where
  size : h ∈ Ioc (0:ℝ) 1
  C : ι → Cell h
  cover : ∀ᵐ x ∂Slide.segment, ∃ j, x ∈ (C j).set
  unique : ∀ᵐ x ∂Slide.segment, ∀ j k, x ∈ (C j).set → x ∈ (C k).set → j = k

namespace Uniform
variable (G : Uniform ι h)

def parts (j : ι) := (G.C j).set

omit [Fintype ι] [DecidableEq ι] in
theorem length (j : ι) : Slide.segment.real (G.parts j) = h := by
  have hs : MeasurableSet (G.parts j) := measurableSet_Ioc
  rw [measureReal_restrict_apply hs,parts,inter_eq_self_of_subset_left (G.C j).subset,
    Cell.set,Real.volume_real_Ioc,(G.C j).width,max_eq_left G.size.1.le]

omit [Fintype ι] [DecidableEq ι] in
theorem partition : Partition Slide.segment G.parts :=
  ⟨fun _ => measurableSet_Ioc,fun j => (G.length j).symm ▸ G.size.1,G.cover,G.unique⟩

abbrev flat := controlSpace Slide.segment G.parts

instance : FiniteDimensional ℝ G.flat := cell_finite G.partition.controls

def mean := G.flat.starProjection

def residual : Pivot →ₗ[ℝ] Pivot := LinearMap.id - G.mean.toLinearMap

theorem residual_apply (u : Pivot) : G.residual u = u - G.mean u := rfl

theorem mean_mem (u : Pivot) : G.mean u ∈ G.flat := G.flat.starProjection_apply_mem _

theorem mean_formula (j : ι) (u : Pivot) :
    ∃ y : ℝ, (∫ x in (G.C j).lo..(G.C j).hi, u x) = h*y ∧
      ∀ᵐ x ∂Slide.segment, x ∈ G.parts j → G.mean u x = y := by
  have c := G.partition.controls
  obtain ⟨y,hy⟩ := c.step _ (G.mean_mem u) j
  refine ⟨y,?_,(ae_restrict_iff' (c.measurable j)).mp hy⟩
  have e : (∫ x in G.parts j, G.mean u x ∂Slide.segment) =
      ∫ x in G.parts j, u x ∂Slide.segment := c.mean _ j
  rw [integral_congr_ae hy,setIntegral_const,smul_eq_mul,G.length,parts,
    (G.C j).actual] at e
  rw [intervalIntegral.integral_of_le (G.C j).lt.le]
  exact e.symm

end Uniform

end UnitGrid

end NonLocalLib.Application.H7.OneSided
