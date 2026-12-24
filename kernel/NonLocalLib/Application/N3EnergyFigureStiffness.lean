module

public import NonLocalLib.Application.N3EnergyFigureLoad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Exact cell integrals at horizon equal to mesh width

For the piecewise constant Galerkin method of Tao, Tian and
Du (2017), Eq. (40), self-interactions have zero jump.
Separated cells do not interact. Adjacent cells see a
triangle, with both orientations included in the stiffness.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N3.Figure

open MeasureTheory Set Filter Topology Function
open NonLocalLib.Kernel NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.ReflectedLoad
open scoped Classical

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

variable {a b h x : ℝ}

/-- Integral of both orientations over the part of one
neighbor cell seen from a point of the previous cell. -/
theorem adjacent_slice (hh : 0 < h) (hx : x ∈ Ioo a (a+h)) :
    (∫ y in Ioo (a+h) (a+h+h), 2*weight box h (y-x)) = (3/h^3)*(x-a) := by
  let s := Ioc (a+h) (x+h)
  have ms : MeasurableSet s := measurableSet_Ioc
  have sub : s ⊆ Ioo (a+h) (a+h+h) :=
    fun _ hy => ⟨hy.1,hy.2.trans_lt (add_lt_add_left hx.2 _)⟩
  have eq : (∫ y in Ioo (a+h) (a+h+h), 2*weight box h (y-x)) =
      ∫ y in Ioo (a+h) (a+h+h), s.indicator (fun _ => 3/h^3) y := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    have pos : x < y := hx.2.trans hy.1
    have e : |y-x|/h ≤ 1 ↔ y ≤ x+h := by
      rw [abs_of_pos (sub_pos.mpr pos),div_le_iff₀ hh,one_mul]
      constructor <;> intro _ <;> linarith
    by_cases t : y ≤ x+h
    · have hv : y ∈ s := ⟨hy.1,t⟩
      rw [indicator_of_mem hv]
      simp only [weight,scaled,box,e.mpr t,ite_true]
      ring
    have hv : y ∉ s := fun z => t z.2
    rw [indicator_of_notMem hv]
    simp [weight,scaled,box,e,t]
  rw [eq,integral_indicator ms,Measure.restrict_restrict ms,
    inter_eq_self_of_subset_left sub,setIntegral_const]
  dsimp only [s]
  rw [Real.volume_real_Ioc_of_le (add_le_add_left hx.1.le _),smul_eq_mul]
  ring

def stiffness (h a : ℝ) :=
   ∫ x in Ioo a (a+h), ∫ y in Ioo (a+h) (a+h+h), 2*weight box h (y-x)

theorem stiffness_eq (hh : 0 < h) (a : ℝ) : stiffness h a = 3/(2*h) := by
  have h1 : stiffness h a = ∫ x in Ioo a (a+h), (3/h^3)*(x-a) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ hx => adjacent_slice hh hx
  rw [h1,integral_const_mul,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hh.le),
    intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,
    smul_eq_mul]
  field_simp
  ring

theorem separated (hh : 0 < h) (sep : a+h+h ≤ b) :
    (∫ x in Ioo a (a+h), ∫ y in Ioo b (b+h), 2*weight box h (y-x)) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
    setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have e : h < |y-x| := lt_of_lt_of_le (by linarith only [sep,hy.1,hx.2]) (le_abs_self _)
  have cut := box_profile.cutoff _ ((one_lt_div hh).mpr e)
  simp [weight,scaled,cut]

theorem cell_force (m : Aligned h a b) (ord : a ≤ b) :
    (∫ x in Ioo a b, corrected box h force x) = slope a - slope b := by
  rw [corrected_cell m,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ord]
  have der (t : ℝ) (_ : t ∈ uIcc a b) : HasDerivAt (fun x => -slope x) (force t) t := by
    simpa only [neg_neg] using! (slope_deriv t).neg
  have hc : Continuous force := by unfold force; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (hc.intervalIntegrable _ _)]
  ring

#print axioms stiffness_eq
#print axioms cell_force

end NonLocalLib.Application.N3.Figure
