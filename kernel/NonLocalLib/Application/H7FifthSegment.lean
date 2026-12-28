module

public import NonLocalLib.Application.H7FifthDomain
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Zero extension, restriction, and full-line translation in L²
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


abbrev Line := Lp ℝ 2 (volume : Measure ℝ)

def restrict (u : Line) : Pivot :=
  ((Lp.memLp u).mono_measure (Measure.restrict_le_self (s := Ioc 0 1))).toLp _

theorem restrict_value (u : Line) : ⇑(restrict u) =ᵐ[Slide.segment] u := MemLp.coeFn_toLp _

theorem restrict_short (u : Line) : ‖restrict u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (restrict_value u)]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)

def restrictLinear : Line →ₗ[ℝ] Pivot where
  toFun := restrict
  map_add' u v := by
    apply Lp.ext
    filter_upwards [restrict_value (u+v),restrict_value u,restrict_value v,
      ae_restrict_of_ae (Lp.coeFn_add u v),Lp.coeFn_add (restrict u) (restrict v)]
      with x hx hu hv he hf
    rw [hx,he,hf,Pi.add_apply,Pi.add_apply,hu,hv]
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [restrict_value (r • u),restrict_value u,
      ae_restrict_of_ae (Lp.coeFn_smul r u),Lp.coeFn_smul r (restrict u)] with x hx hu he hf
    rw [hx,he,RingHom.id_apply,hf,Pi.smul_apply,Pi.smul_apply,hu]

def cut : Line →L[ℝ] Pivot :=
  restrictLinear.mkContinuous 1 (fun u => (restrict_short u).trans_eq (one_mul _).symm)

def extend (u : Pivot) : Line :=
  ((memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr
    (show MemLp u 2 ((volume : Measure ℝ).restrict (Ioc 0 1)) from Lp.memLp u)).toLp _

theorem extend_value (u : Pivot) :
    ⇑(extend u) =ᵐ[volume] (Ioc (0:ℝ) 1).indicator u := MemLp.coeFn_toLp _

theorem extend_norm (u : Pivot) : ‖extend u‖ = ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (extend_value u),
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]

def extendIsometry : Pivot →ₗᵢ[ℝ] Line where
  toFun := extend
  map_add' u v := by
    apply Lp.ext
    filter_upwards [extend_value (u+v),extend_value u,extend_value v,
      ae_imp_of_ae_restrict (Lp.coeFn_add u v),Lp.coeFn_add (extend u) (extend v)]
      with x hx hu hv he hf
    rw [hx,hf,Pi.add_apply,hu,hv]
    by_cases h : x ∈ Ioc (0:ℝ) 1
    · simp only [indicator_of_mem h,he h,Pi.add_apply]
    simp only [indicator_of_notMem h,zero_add]
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [extend_value (r • u),extend_value u,
      ae_imp_of_ae_restrict (Lp.coeFn_smul r u),Lp.coeFn_smul r (extend u)] with x hx hu he hf
    rw [hx,RingHom.id_apply,hf,Pi.smul_apply,hu]
    by_cases h : x ∈ Ioc (0:ℝ) 1
    · simp only [indicator_of_mem h,he h,Pi.smul_apply]
    simp only [indicator_of_notMem h,smul_zero]
  norm_map' := extend_norm

def shiftLine (t : ℝ) : Line →ₗᵢ[ℝ] Line :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_sub_right volume t)

theorem shift_value (t : ℝ) (u : Line) :
    ∀ᵐ x ∂(volume : Measure ℝ), shiftLine t u x = u (x-t) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_right _ _)

theorem shift_continuous (u : Line) : Continuous (fun t => shiftLine t u) := by
  let f : C(ℝ × ℝ,ℝ) := ⟨fun z => z.2-z.1,continuous_snd.sub continuous_fst⟩
  exact (continuous_const (y := u)).compMeasurePreservingLp f.curry.continuous
    (fun t => measurePreserving_sub_right volume t) (by norm_num)

#print axioms extendIsometry
#print axioms shift_continuous

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
