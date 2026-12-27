module

public import NonLocalLib.Application.H7SideProject
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A jointly measurable representative of the translated fractional integrand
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

def integrand (p : ℝ) (u : Pivot) (t x : ℝ) :=
  if t < x then kernel p t * u (x-t) else 0

theorem meas (p : ℝ) (u : Pivot) :
    Measurable (Function.uncurry (integrand p u)) := by
  have h := (Lp.stronglyMeasurable u).measurable
  change Measurable (fun z : ℝ × ℝ => if z.1 < z.2 then kernel p z.1 * u (z.2-z.1) else 0)
  apply Measurable.ite (measurableSet_lt measurable_fst measurable_snd) _ measurable_const
  apply Measurable.mul
  · unfold kernel
    fun_prop
  exact h.comp (measurable_snd.sub measurable_fst)

omit [CompleteSpace H] in
theorem read_field (p : ℝ) (v : H) (ht : t ∈ Icc (0:ℝ) 1) :
    ⇑(A.J (L.S.field p v t)) =ᵐ[Slide.segment] integrand p (A.J v) t := by
  rw [field,map_smul]
  filter_upwards [A.forward t ht v,Lp.coeFn_smul (kernel p t)
    (A.J (L.S.move t v))] with x hx he
  rw [he,Pi.smul_apply,hx,smul_eq_mul,integrand,mul_ite,mul_zero]

theorem l1 (u : Pivot) : (∫ x, ‖u x‖ ∂Slide.segment) ≤ ‖u‖^2+1 := by
  have h := integral_mono (integrable u).norm ((squared u).add (integrable_const (1:ℝ)))
    (show (fun x => ‖u x‖) ≤ (fun x => u x^2)+(fun _ => (1:ℝ)) from
      fun x => by
        simp only [Pi.add_apply,Real.norm_eq_abs]
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u x+1)],by nlinarith [sq_nonneg (u x-1)]⟩)
  simp only [Pi.add_apply] at h
  rw [integral_add (squared u) (integrable_const _),← square,integral_const,smul_eq_mul] at h
  simpa [Slide.segment,Real.volume_real_Ioc] using h

omit [CompleteSpace H] in
theorem integrand_bound (p : ℝ) (v : H) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x, ‖integrand p (A.J v) t x‖ ∂Slide.segment) ≤ kernel p t * (‖v‖^2+1) := by
  have hk : 0 ≤ kernel p t := Real.rpow_nonneg ht.1 _
  have hc : (fun x => ‖integrand p (A.J v) t x‖) =ᵐ[Slide.segment]
      fun x => kernel p t * ‖A.J (L.S.move t v) x‖ := by
    filter_upwards [A.forward _ ht v] with x hx
    rw [hx,integrand]
    split <;> simp [norm_mul,Real.norm_of_nonneg hk]
  rw [integral_congr_ae hc,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hk
  apply (l1 _).trans
  rw [A.J.norm_map]
  exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (L.S.short _ ht.1 v) 2) _

end Reading

end UnitGrid

end NonLocalLib.Application.H7.OneSided
