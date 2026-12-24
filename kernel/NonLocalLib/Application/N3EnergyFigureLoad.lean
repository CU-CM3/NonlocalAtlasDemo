module

public import NonLocalLib.Application.N3EnergyFigureData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Cancellation of the reflected load on each constant element

Tao, Tian and Du (2017), Eqs. (15), (27), (40), §5.4.
With horizon equal to the cell width, the entire left
correction lies in the first cell and the entire right
correction in the last. Each integrates to zero because
the corresponding two-point integrand is antisymmetric.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N3.Figure

open MeasureTheory Set Filter Topology Function
open NonLocalLib.Kernel NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.ReflectedLoad
open scoped Classical

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

variable {a b c h : ℝ}

/-- The open cell endpoints align with the two horizon layers. -/
structure Aligned (h a b : ℝ) : Prop where
  pos : 0 < h
  sub : Ioo a b ⊆ J
  left : (a = 0 ∧ b = h) ∨ h ≤ a
  right : (a = 1-h ∧ b = 1) ∨ b ≤ 1-h

theorem reflected_off (hh : 0 < h) (x : ℝ)
    (off : (c = 0 ∧ h ≤ x) ∨ (c = 1 ∧ x ≤ 1-h)) :
    part box h c force x = 0 := by
  unfold part Schur.correction
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have t : h < |x+y-2*c| := by
    rcases off with ⟨rfl,l⟩|⟨rfl,r⟩
    · exact lt_of_lt_of_le (by linarith only [l,hy.1]) (le_abs_self _)
    exact lt_of_lt_of_le (by linarith only [r,hy.2]) (neg_le_abs _)
  have z := box_profile.cutoff _ ((one_lt_div hh).mpr t)
  simp [reflected,weight,scaled,z]

theorem active_cell (sub : Ioo a b ⊆ J)
    (outside : ∀ x ∈ J, x ∉ Ioo a b → part box h c force x = 0)
    (zero : (∫ x in J, part box h c force x) = 0) :
    (∫ x in Ioo a b, part box h c force x) = 0 := by
  have eq : (∫ x in Ioo a b, part box h c force x ∂μ) =
      ∫ x in J, part box h c force x := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact outside x hx
  rw [Measure.restrict_restrict measurableSet_Ioo,inter_eq_self_of_subset_left sub] at eq
  exact eq.trans zero

theorem part_cell (m : Aligned h a b) (hc : c = 0 ∨ c = 1) :
    (∫ x in Ioo a b, part box h c force x) = 0 := by
  have z := (part_bound box_profile m.pos hc (by unfold force; fun_prop) force_mem).2.1
  rcases hc with rfl|rfl
  · rcases m.left with ⟨rfl,rfl⟩|l
    · refine active_cell m.sub (fun x hx he =>
        reflected_off m.pos x (.inl ⟨rfl,le_of_not_gt (fun h => he ⟨hx.1,h⟩)⟩)) z
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      reflected_off m.pos x (.inl ⟨rfl,l.trans hx.1.le⟩)
  rcases m.right with ⟨rfl,rfl⟩|r
  · refine active_cell m.sub (fun x hx he =>
      reflected_off m.pos x (.inr ⟨rfl,le_of_not_gt (fun h => he ⟨h,hx.2⟩)⟩)) z
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
    reflected_off m.pos x (.inr ⟨rfl,hx.2.le.trans r⟩)

theorem corrected_cell (m : Aligned h a b) :
    (∫ x in Ioo a b, corrected box h force x) = ∫ x in Ioo a b, force x := by
  have meas : Measurable force := by unfold force; fun_prop
  have d : volume.restrict (Ioo a b) ≤ μ := Measure.restrict_mono m.sub le_rfl
  have il := ((part_bound box_profile m.pos (.inl rfl) meas force_mem).1.integrable
    (by norm_num)).mono_measure d
  have ir := ((part_bound box_profile m.pos (.inr rfl) meas force_mem).1.integrable
    (by norm_num)).mono_measure d
  have both : IntegrableOn (fun x => part box h 0 force x + part box h 1 force x)
      (Ioo a b) := il.add ir
  rw [integral_congr_ae ((ae_parts box_profile m.pos meas force_mem).filter_mono (ae_mono d))]
  change (∫ x in Ioo a b, force x -
    1 / 2 * (part box h 0 force x + part box h 1 force x)) = _
  rw [integral_sub ((force_mem.integrable (by norm_num)).mono_measure d) (both.const_mul _),
    integral_const_mul,integral_add il ir,part_cell m (.inl rfl),part_cell m (.inr rfl)]
  ring

#print axioms corrected_cell

end NonLocalLib.Application.N3.Figure
