module
public import NonLocalLib.Kernel.VerticalMean
public import NonLocalLib.Kernel.RecoveryOnSet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing from clipped traces to a field with a transverse bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {a b t : ℝ} {v : E → ℝ} {G : Screen e → ℝ} {z : Screen e}

def crop (m : ℕ) (s : ℝ) := min (m:ℝ) (max (-(m:ℝ)) s)

theorem crop_cont (m : ℕ) : Continuous (crop m) := by unfold crop; fun_prop

theorem crop_size (m : ℕ) (s : ℝ) : ‖crop m s‖ ≤ m ∧ ‖crop m s‖ ≤ ‖s‖ := by
  simp only [crop,Real.norm_eq_abs,abs_le]
  have hn : (0:ℝ) ≤ m := by positivity
  constructor
  · exact ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  · exact ⟨le_min (by linarith [abs_nonneg s]) ((neg_abs_le s).trans (le_max_right _ _)),
      (min_le_right _ _).trans (max_le (by linarith [abs_nonneg s]) (le_abs_self _))⟩

theorem crop_cost (m : ℕ) {s u c : ℝ} (hu : ‖s‖ ≤ u) (hc : c ≤ m) :
    ‖s - crop m s‖ ≤ ‖u-c‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
  rw [Real.norm_eq_abs,abs_le] at hu
  have hn : (0:ℝ) ≤ m := by positivity
  have := hu.1
  have := hu.2
  unfold crop
  have hd := le_abs_self (u-c)
  have hz := abs_nonneg (u-c)
  rcases le_total s (-(m:ℝ)) with h|h
  · rw [max_eq_left h,min_eq_right (by linarith : -(m:ℝ) ≤ m)]
    constructor <;> linarith
  rw [max_eq_right h]
  rcases le_total (m:ℝ) s with h|h
  · rw [min_eq_left h]
    constructor <;> linarith
  rw [min_eq_right h]
  constructor <;> linarith

theorem crop_integrable (hi : Integrable v volume) (m : ℕ) :
    Integrable (crop m ∘ v) volume :=
  hi.mono ((crop_cont m).comp_aestronglyMeasurable hi.aestronglyMeasurable)
    (Eventually.of_forall fun x => (crop_size m (v x)).2)

#print axioms crop_cont
#print axioms crop_size
#print axioms crop_cost
#print axioms crop_integrable

end NonLocalLib.Kernel.Slicing
