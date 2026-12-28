module

public import NonLocalLib.Application.H7FifthRough

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The operator-domain trajectory and the elliptic graph under time evolution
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
variable (hs : s ∈ Ioo (0:ℝ) 1) (hr : 3/4 < s)



variable {x y : ℝ → Pivot} {v f g : Pivot}

def inverse (J : Bounds (interval.form hs) (interval.embed hs) B) : Pivot →L[ℝ] Pivot :=
  ((interval.embed hs).comp (inverseMap J (elliptic hs hr))).mkContinuous (B*(B^2))
    (fun w => by
      rw [mul_assoc]
      exact (J.incl ((elliptic hs hr).u w)).trans (mul_le_mul_of_nonneg_left
        (Grid.exact_stability J (elliptic hs hr) w) J.nonneg))

include hs hr
theorem graph_load_unique (hv : EllipticGraph (2*s) v f)
    (hw : EllipticGraph (2*s) v g) : f = g := by
  obtain ⟨_,_,_,O,J⟩ := physical_bounds hs hr
  obtain ⟨u,hu,he⟩ := (graph_iff hs hr).mp hv
  obtain ⟨w,hw,hf⟩ := (graph_iff hs hr).mp hw
  have eq := embedding_injective O J (hu.trans hw.symm)
  rw [eq] at he
  apply sub_eq_zero.mp
  apply separates hs
  intro z
  rw [inner_sub_left,← he,← hf,sub_self]

omit hs hr in
theorem commute (ha : 0 < α) (ht : 0 < t) (hx : Continuous x) (T : Pivot →L[ℝ] Pivot) :
    T (realFractional α x t) = realFractional α (fun u => T (x u)) t := by
  have hi : IntervalIntegrable (fun r => Slide.kernel α r • x (t-r)) volume 0 t :=
    (kernel_int ha 0 t).smul_continuousOn
      (hx.comp ((continuous_const (y := t)).sub continuous_id')).continuousOn
  rw [realFractional,realFractional,← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le,← intervalIntegral.integral_of_le ht.le]
  simp only [div_eq_inv_mul,mul_smul,intervalIntegral.integral_smul,map_smul]
  unfold Slide.kernel at hi
  rw [← T.intervalIntegral_comp_comm hi]
  simp only [map_smul]

theorem operator_solution (ha : 0 < α) (hv : EllipticGraph (2*s) v f)
    (hy : Continuous y) (he : ∀ t, Solution (2*s) α t f y)
    (J : Bounds (interval.form hs) (interval.embed hs) B) (t : ℝ) :
    Solution (2*s) α t v (fun r => inverse hs hr J (y r)) := by
  let L := inverse hs hr J
  have hi : L f = v := (invert_weak hs hr J).mp hv
  refine ⟨(L.continuous.comp hy).continuousOn,by rw [(he t).trace]; exact hi,?_⟩
  intro r hr'
  apply (invert_weak hs hr J).mpr
  change L (v-L (y r)) = _
  have hl : L (f-y r) = realFractional α y r := (invert_weak hs hr J).mp ((he t).law r hr')
  rw [map_sub,hi] at hl
  rw [hl,commute ha hr'.1 hy L]

#print axioms graph_load_unique
#print axioms operator_solution

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
