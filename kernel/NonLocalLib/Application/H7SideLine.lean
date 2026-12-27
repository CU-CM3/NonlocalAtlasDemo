module

public import NonLocalLib.Application.H7SidePhysicalEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A cellwise constant derivative gives the affine representative on each interval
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

namespace Uniform
variable (G : Uniform ι h) (A : Reading L T e)

omit [Fintype ι]
theorem cellwise (j : ι) {v : Pivot} (hv : v ∈ G.flat) :
    ∃ d : ℝ, ∀ᵐ x ∂(volume : Measure ℝ), x ∈ (G.C j).set → v x = d := by
  obtain ⟨d,hd⟩ := G.partition.controls.step v hv j
  rw [parts,(G.C j).actual] at hd
  exact ⟨d,ae_imp_of_ae_restrict hd⟩

theorem affine {v : X} (hv : A.J (L.d v) ∈ G.flat) (j : ι) :
    ∃ b d : ℝ, ∀ᵐ x ∂(volume : Measure ℝ), x ∈ (G.C j).set →
      A.J (i v) x = b + x*d ∧ A.J (L.d v) x = d := by
  obtain ⟨d,hd⟩ := G.cellwise j hv
  let u := A.J (L.d v)
  let C := G.C j
  refine ⟨(∫ r in (0:ℝ)..C.lo, u r) - C.lo*d,d,?_⟩
  filter_upwards [hd,ae_imp_of_ae_restrict (A.read_primitive v)] with x hx he h
  refine ⟨?_,hx h⟩
  have hx' := C.subset h
  have hi : IntervalIntegrable (fun y => u y) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (integrable u)
  have h₁ : uIcc 0 C.lo ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le C.first,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (C.lt.le.trans C.last)
  have h₂ : uIcc C.lo x ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le h.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc C.first hx'.2
  have h₃ : (∫ r in C.lo..x, u r) = (x-C.lo)*d := by
    rw [← smul_eq_mul,← intervalIntegral.integral_const]
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le h.1.le]
    exact hd.mono (fun y hy h' => hy ⟨h'.1,h'.2.trans h.2⟩)
  rw [he hx',← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set h₁)
    (hi.mono_set h₂),h₃]
  ring

end Uniform

end UnitGrid

end NonLocalLib.Application.H7.OneSided
