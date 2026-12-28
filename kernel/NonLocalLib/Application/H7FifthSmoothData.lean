module

public import NonLocalLib.Application.H7FifthExistence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Actual continuous solutions for strong data on the physical interval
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



def elliptic (hs : s ∈ Ioo (0:ℝ) 1) (hr : 3/4 < s) :
    Response (interval.form hs) (interval.embed hs) ⊥ where
  u f := (physical_solve hs hr f).choose
  uh _ := 0
  weak f := (physical_solve hs hr f).choose_spec.1
  test _ y hy := by
    have hz : y = 0 := by simpa using hy
    rw [hz]
    simp
  member _ := Submodule.zero_mem _

include hs hr
theorem elliptic_spec (f : Pivot) :
    EllipticGraph (2*s) (interval.embed hs ((elliptic hs hr).u f)) f :=
  (physical_solve hs hr f).choose_spec.2

theorem invert_weak {B : ℝ} (J : Bounds (interval.form hs) (interval.embed hs) B)
    {v f : Pivot} :
    EllipticGraph (2*s) v f ↔
      (interval.embed hs).comp (inverseMap J (elliptic hs hr)) f = v := by
  change EllipticGraph _ v f ↔ interval.embed hs ((elliptic hs hr).u f) = v
  exact ⟨fun h => graph_unique (elliptic_spec hs hr _) h,
    fun h => h ▸ elliptic_spec hs hr f⟩

theorem component (ha : 0 < α)
    {T : SegmentL2.CSpace →ₗ[ℂ] SegmentL2.CSpace}
    (J : Bounds (interval.form hs) (interval.embed hs) B)
    (hT : (SegmentL2.coords (direct hs).J).Extends T
      ((interval.embed hs).comp (inverseMap J (elliptic hs hr))))
    {v : SegmentL2.CSpace} {x : ℝ → SegmentL2.CSpace} (h : Mild T α t v x) :
    Solution (2*s) α t (SegmentL2.re v) (fun r => SegmentL2.re (x r)) := by
  refine ⟨SegmentL2.re.continuous.comp_continuousOn h.cont,by rw [h.trace],?_⟩
  intro r hx
  apply (invert_weak hs hr J).mpr
  have hw : SegmentL2.re (T (v-x r)) =
      (interval.embed hs).comp (inverseMap J (elliptic hs hr)) (SegmentL2.re (v-x r)) :=
    (hT _).1
  rw [h.law r hx,map_sub] at hw
  exact hw.symm.trans (real_component ha (h.restrict hx.2).cont hx.1 SegmentL2.re)

-- claim: H7-t4-1@1
/-- Every initial datum of the displayed operator-domain form admits an
actual continuous solution. It is not required as an existence premise. -/
theorem solution_exists (ha : 0 < α) (ha' : α < 1) {v f : Pivot}
    (hv : EllipticGraph (2*s) v f) :
    ∃ x : ℝ → Pivot, Continuous x ∧ ∀ t, Solution (2*s) α t v x := by
  obtain ⟨B,_,_,_,J⟩ := physical_bounds hs hr
  let Z := SegmentL2.coords (direct hs).J
  let W := SegmentL2.axis (direct hs).J
  let P := elliptic hs hr
  let T := W.complexify ((interval.embed hs).comp (inverseMap J P))
  have hT : Z.Extends T (interval.embed hs ∘ P.u) := W.complexifies _
  have S := Z.angle J hT (fun f _ => P.weak f _)
  have hb : 1 ≤ B^2 := by nlinarith [J.one]
  obtain ⟨d,θ,A⟩ := narrow_exists hb
  have hK := zero_lt_one.trans_le hb
  have hf : SegmentL2.re (T (W.lift f)) = v := by
    change Z.x (T (W.lift f)) = _
    rw [(hT _).1,W.re]
    exact (invert_weak hs hr J).mp hv
  refine ⟨fun r => SegmentL2.re (T (W.lift f) - slab α S hK r (W.lift f)),?_,?_⟩
  · exact SegmentL2.re.continuous.comp (continuous_const.sub
      ((slab_cont A ha ha' S hK).clm_apply continuous_const))
  intro t
  rw [← hf]
  exact component hs hr ha J hT (slab_solution A ha ha' S hK (W.lift f) t)

#print axioms solution_exists

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
