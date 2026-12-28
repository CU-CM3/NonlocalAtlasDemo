module

public import NonLocalLib.Application.H5PathGrids
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Measurable evaluation on the two sides of first passage

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1702–1704.
DOI 10.1214/13-AOP905.
Recover the left and right values of the actual space–time process
at (2.4), with their distinct ages and residual lifetimes.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

def sample (b : Bool) (u : ℝ≥0) (p : Coordinates X) : X × ℝ :=
  limUnder atTop (fun n => p (timeAt b n u))

theorem coordinate_sample_meas (b : Bool) :
    Measurable (fun z : ℝ≥0 × Coordinates X => sample b z.1 z.2) :=
  (StronglyMeasurable.limUnder (l:=atTop)
    (f:=fun n (z : ℝ≥0 × Coordinates X) => z.2 (timeAt b n z.1)) (fun n => (time_sample_meas b n).stronglyMeasurable)).measurable

theorem sample_meas (b : Bool) :
    Measurable (fun z : ℝ≥0 × Path X => sample b z.1 z.2) :=
  (coordinate_sample_meas b).comp
    (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))

structure Regular (p : Path X) : Prop extends Clock p where
  right : ∀ u, Tendsto p (𝓝[>] u) (𝓝 (p u))
  left : ∀ u, 0 < u → ∃ z, Tendsto p (𝓝[<] u) (𝓝 z)

variable {p : Path X}

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem sample_zero (p : Path X) : sample true 0 p = p 0 := by
  simp only [sample,time_zero]
  exact Tendsto.limUnder_eq tendsto_const_nhds

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.after (h : Regular p) (u : ℝ≥0) : sample false u p = p u :=
  ((h.right u).comp (from_right u)).limUnder_eq

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.before (h : Regular p) (hu : 0 < u) :
    Tendsto p (𝓝[<] u) (𝓝 (sample true u p)) := by
  obtain ⟨z,hz⟩ := h.left u hu
  unfold sample
  rw [show limUnder atTop (fun n => p (timeAt true n u)) = z from
    (hz.comp (from_left hu)).limUnder_eq]
  exact hz

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.converges (h : Regular p) (b : Bool) (u : ℝ≥0) :
    Tendsto (fun n => p (timeAt b n u)) atTop (𝓝 (sample b u p)) := by
  cases b
  · rw [h.after]
    exact (h.right u).comp (from_right u)
  rcases eq_zero_or_pos u with h0|hp
  · simp only [h0,sample_zero,time_zero]
    exact tendsto_const_nhds
  exact (h.before hp).comp (from_left hp)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.translate_sample (h : Regular p) (b : Bool) (u : ℝ≥0) (c : ℝ) :
    sample b u (shift c p) = move c (sample b u p) := by
  have hc : Continuous (move (X:=X) c) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  exact (hc.continuousAt.tendsto.comp (h.converges b u)).limUnder_eq

end NonLocalLib.Application.H5Path
