module
public import NonLocalLib.Kernel.LineIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identification of the actual one-dimensional jump set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}
open NonLocalLib.Kernel.SliceLimit (Test jumps)
open scoped ContDiff
variable {a b : ℝ} {D : Set E} {w f g : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fiber_atom (J : Set E) (e : E) (z : Screen e) (t : ℝ) (v : ℝ) :
    (fiber J e z).real {t} * v ≠ 0 ↔ point e z t ∈ J ∧ v ≠ 0 := by
  rw [fiber,measureReal_def,Measure.restrict_apply (measurableSet_singleton _)]
  by_cases ht : t ∈ chord J e z
  · rw [singleton_inter_of_mem ht,Measure.count_singleton,ENNReal.toReal_one,one_mul]
    exact (and_iff_right ht).symm
  rw [singleton_inter_of_notMem ht,measure_empty,ENNReal.toReal_zero,zero_mul]
  exact iff_of_false (not_ne_iff.mpr rfl) (fun hx => ht hx.1)

theorem Directional.jumps_on_lines (h : Directional k D J N e w f g)
    (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) :
    ∀ᵐ z : Screen e ∂volume, jumps (chord D e z) (w ∘ point e z) =
      chord {x ∈ J | g x ≠ 0} e z := by
  filter_upwards [h.on_line hd he, (split_integrable he h.vol_int).prod_left_ae,
    h.oriented.lines_integrable hd he h.meas h.surf_int] with z hz hf hg
  ext t
  by_cases ht : t ∈ chord D e z
  · obtain ⟨a,b,ha,hr⟩ := hz t ht
    exact (primitive_jump hf hg hr ha ht).trans (fiber_atom _ _ _ _ _)
  exact iff_of_false (fun hx => ht hx.1) (fun hx => ht (h.inside hx.1))

#print axioms fiber_atom
#print axioms Directional.jumps_on_lines

end NonLocalLib.Kernel.Slicing
