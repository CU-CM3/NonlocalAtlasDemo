module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Right derivative of a translated resolvent

The scalar orbit only needs continuity and boundedness. Translating
the integral exposes the boundary term, so no differentiability of
the original orbit or interchange of derivatives is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.ShiftResolvent

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Real Function

variable {F : ℝ → ℂ} {r a C : ℝ}

def orbit (F : ℝ → ℂ) (a r : ℝ) :=
  ∫ y in Ioi (0:ℝ), (exp (-a*y) : ℂ)*F (y+r)

theorem shift (f : ℝ → ℂ) (r : ℝ) :
    (∫ y in Ioi (0:ℝ), f (y+r)) = ∫ y in Ioi r, f y := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi r).indicator f) r]
  apply integral_congr_ae
  filter_upwards with y
  simp only [indicator,mem_Ioi,lt_add_iff_pos_left]

theorem translate (hr : 0 ≤ r) (f : ℝ → ℂ) (hi : IntegrableOn f (Ioi (0:ℝ))) :
    (∫ y in Ioi (0:ℝ), f (y+r)) = (∫ y in Ioi (0:ℝ), f y) - ∫ y in (0:ℝ)..r, f y := by
  rw [shift,intervalIntegral.integral_of_le hr,eq_sub_iff_add_eq,add_comm]
  rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hr)),Ioc_union_Ioi_eq_Ioi hr]

theorem factor (hc : Continuous F) (hb : ∀ y, ‖F y‖ ≤ C)
    (ha : 0 < a) (hr : 0 ≤ r) :
    orbit F a r = (exp (a*r) : ℂ) * (orbit F a 0 -
      ∫ y in (0:ℝ)..r, (exp (-a*y) : ℂ)*F y) := by
  let f := fun y => (exp (-a*y) : ℂ)*F y
  have hi : IntegrableOn f (Ioi (0:ℝ)) := by
    have he : IntegrableOn (fun y => (exp (-a*y) : ℂ)) (Ioi (0:ℝ)) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).ofReal
    exact he.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hb)
  have hz : orbit F a 0 = ∫ y in Ioi (0:ℝ), f y := by simp [orbit,f]
  rw [hz,← translate hr f hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  dsimp [f]
  rw [← mul_assoc,← Complex.ofReal_mul,← exp_add,show a*r + -a*(y+r) = -a*y by ring]

theorem derivative (hc : Continuous F) (hb : ∀ y, ‖F y‖ ≤ C) (ha : 0 < a) :
    HasDerivWithinAt (orbit F a) ((a:ℂ)*orbit F a 0 - F 0) (Ici 0) 0 := by
  let f := fun y => (exp (-a*y) : ℂ)*F y
  have hf : Continuous f := by unfold f; fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (0:ℝ) 0)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul a).exp.ofReal_comp).mul
    (h.const_sub (orbit F a 0))
  have hx : HasDerivAt (fun r => (exp (a*r):ℂ)*(orbit F a 0 - ∫ y in (0:ℝ)..r, f y))
      ((a:ℂ)*orbit F a 0 - F 0) 0 := by
    simpa [f,sub_eq_add_neg,Pi.mul_def] using hd
  exact hx.hasDerivWithinAt.congr (fun _ hr => factor hc hb ha hr) (factor hc hb ha le_rfl)

#print axioms derivative

end NonLocalLib.Kernel.ShiftResolvent
