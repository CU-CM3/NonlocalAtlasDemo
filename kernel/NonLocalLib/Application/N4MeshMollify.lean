module

public import NonLocalLib.Application.N4MeshStrong
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong approximation in the singular part of the norm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s p L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}

open E6Continue.Density


omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Sob.lift (hu : Sob μ s u) : Lift (pairs μ s) u (hu.diff.toLp _) :=
  ⟨hu.meas,hu.diff.coeFn_toLp⟩

theorem Sob.smooth_diff (hu : Sob μ s u) (hb : ∀ x, |u x| ≤ B) (hi : Integrable u μ)
    (β : ContDiffBump (0:E)) :
    ContDiff ℝ ∞ (smooth μ β u) ∧ MemLp (inc (smooth μ β u)) 2 (pairs μ s) ∧
    (∫ z, inc (smooth μ β u) z ^ 2 ∂pairs μ s) ≤ ∫ z, inc u z ^ 2 ∂pairs μ s := by
  obtain ⟨hd,P,hP,hle⟩ := smooth_lift β hu.lift hb hi
  refine ⟨hd,(Lp.memLp P).ae_eq hP.rep,?_⟩
  exact (square hP).2.trans_le (hle.trans_eq (square hu.lift).2.symm)

theorem smooth_limit (hu : Sob μ s u) (hb : ∀ x, |u x| ≤ B) (hi : Integrable u μ)
    {β : ℕ → ContDiffBump (0:E)}
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => smooth μ (β n) u x) atTop (𝓝 (u x))) :
    Tendsto (fun n => ∫ z, inc (u-smooth μ (β n) u) z ^ 2 ∂pairs μ s) atTop (𝓝 0) := by
  simp only [inc_sub,Pi.sub_apply]
  apply strong_sq hu.diff (fun n => (hu.smooth_diff hb hi (β n)).2.1)
    (fun n => (hu.smooth_diff hb hi (β n)).2.2)
  have h : pairs μ s ≪ μ.prod μ := withDensity_absolutelyContinuous _ _
  apply Eventually.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr h)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae ht] with z hx hy
  exact hx.sub hy

end NonLocalLib.Application.N4.Conforming
