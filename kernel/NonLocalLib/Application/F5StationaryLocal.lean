module

public import NonLocalLib.Application.F5StationaryWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, local test fields and monotonicity of area
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

namespace Approx

variable (m : Approx b Ω E)

theorem flux_le (hf : WeightFn f) (hv : Regular Ω V) (hh : ∀ z, ‖V z‖ ≤ f z) :
    flux b E V ≤ m.area f := by
  obtain ⟨C,hC,hb⟩ := hf.bound
  let g : X → ℝ := (fun _ => C) - f
  have hg : WeightFn g := (weight_const n C).sub hf
  have hj : flux b E V + m.area g ≤ C*m.total := by
    refine le_of_tendsto ((m.area_limit hg).const_add (flux b E V)) ?_
    filter_upwards with i
    have hr := (m.fields i).regular.smul hg.smooth
    change flux b E V + flux b E (g • m.seq i) ≤ _
    rw [← hv.flux_add hr]
    refine m.bound.scale (hv.add hr) hC ?_
    intro z
    have hn : 0 ≤ g z := sub_nonneg.mpr ((le_abs_self _).trans (hb z))
    change ‖V z + g z • m.seq i z‖ ≤ C
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg hn]
    have he : g z = C-f z := rfl
    linarith [mul_le_of_le_one_right hn ((m.fields i).bound z),hh z]
  unfold g at hj
  rw [m.area_sub (weight_const n C) hf,m.area_const] at hj
  linarith

theorem area_pos (hf : WeightFn f) (hh : ∀ z, 0 ≤ f z) : 0 ≤ m.area f := by
  rw [← flux_zero b E]
  exact m.flux_le hf (regular_zero _) (by simpa using hh)

theorem mono (hf : WeightFn f) (hg : WeightFn g) (hh : ∀ z, f z ≤ g z) : m.area f ≤ m.area g := by
  rw [← sub_nonneg,← m.area_sub hg hf]
  exact m.area_pos (hg.sub hf) (fun z => sub_nonneg.mpr (hh z))

theorem area_small (hf : WeightFn f) (hh : ∀ z, |f z| ≤ C) : |m.area f| ≤ C*m.total := by
  have hu := m.mono hf (weight_const n C) (fun z => (abs_le.mp (hh z)).2)
  have hl := m.mono (weight_const n (-C)) hf (fun z => (abs_le.mp (hh z)).1)
  rw [m.area_const] at hu hl
  exact abs_le.mpr ⟨by linarith,hu⟩

#print axioms flux_le

end Approx

end NonLocalLib.Application.F5.ClassicalArea
