module

public import NonLocalLib.Kernel.SliceProfile
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Lipton 2016, equations (6.119)–(6.120) and Theorem 6.11 -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Sections
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.SliceLimit

open scoped RealInnerProductSpace ENNReal

variable {d : ℕ}

abbrev Plane (d : ℕ) := EuclideanSpace ℝ (Fin d)

def lineSet (D : Set (Plane d)) (e y : Plane d) := {t : ℝ | y + t • e ∈ D}

def sectionValue (u : Plane d → Plane d) (e y : Plane d) (t : ℝ) := ⟪u (y + t • e),e⟫

theorem open_section {D : Set (Plane d)} (ho : IsOpen D) (e y : Plane d) :
    IsOpen (lineSet D e y) :=
  ho.preimage (show Continuous (fun t : ℝ => y + t • e) by fun_prop)

theorem finite_section {D : Set (Plane d)} (hb : Bornology.IsBounded D)
    {e : Plane d} (he : ‖e‖ = 1) (y : Plane d) :
    IsFiniteMeasure (volume.restrict (lineSet D e y)) := by
  obtain ⟨K,hK⟩ := hb.exists_norm_le
  have hs : lineSet D e y ⊆ Icc (-(K+‖y‖)) (K+‖y‖) := by
    intro t ht
    have h := (norm_sub_le (y+t • e) y).trans (add_le_add (hK _ ht) le_rfl)
    rw [add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs] at h
    exact abs_le.mp h
  exact ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
            exact (measure_mono hs).trans_lt measure_Icc_lt_top⟩

theorem zero_count (J : Finset ℝ) : Measure.hausdorffMeasure 0 (J : Set ℝ) = J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert x J hx ih =>
    have hd : Disjoint ({x} : Set ℝ) (J : Set ℝ) := Set.disjoint_singleton_left.mpr hx
    rw [Finset.coe_insert,Set.insert_eq,measure_union hd J.measurableSet,
      Measure.hausdorffMeasure_zero_singleton,
      ih,Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_comm]

theorem energy_formula {O : Set ℝ} {u : ℝ → ℝ} (R : Derivative O u)
    (ho : IsOpen O) (a b : ℝ) : griffith O a b u =
    ENNReal.ofReal (a * (∫ t in O, R.g t ^ 2) +
      b * (Measure.hausdorffMeasure 0 (R.J : Set ℝ)).toReal) := by
  rw [zero_count,ENNReal.toReal_natCast,R.griffith_eq ho]

#print axioms open_section
#print axioms finite_section
#print axioms zero_count
#print axioms energy_formula
end NonLocalLib.Application.P19Sections
