module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · A single finite-sample event for the full grid and both labels
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

open G7Sampling

abbrev Probe (h : ℝ) := Fin (count h) ⊕ Bool

def test (h : ℝ) : Probe h → UnitAddCircle → ℝ :=
  Sum.elim (fun i => seen h (node h i)) (fun b => link h (loc b))

theorem measurable_test (h : ℝ) (j : Probe h) : Measurable (test h j) := by
  cases j with
  | inl i => exact measurable_const.indicator isClosed_closedBall.measurableSet
  | inr b => exact (link_cts h _).measurable

variable {h : ℝ} {n : ℕ}

theorem small_test (hh : 0 < h) (j : Probe h) (y : UnitAddCircle) : |test h j y| ≤ 8 := by
  cases j with
  | inl i =>
    change |seen h (node h i) y| ≤ 8
    rw [seen_value]
    split <;> norm_num
  | inr b =>
    change |link h (loc b) y| ≤ 8
    rw [abs_of_nonneg (link_bounds hh _ _).1]; exact (link_bounds hh _ _).2

theorem second (hh : 0 < h) (j : Probe h) : (∫ y, test h j y^2 ∂law) ≤ 8^2*1*1 := by
  have he (y : UnitAddCircle) : test h j y^2 ≤ 8^2 :=
    sq_le_sq.mpr (by simpa using small_test hh j y)
  have hu := integral_mono_of_nonneg (μ:=law) (ae_of_all _ fun y => sq_nonneg (test h j y))
    (integrable_const ((8:ℝ)^2)) (ae_of_all _ he)
  simpa using hu

def accurate (z : Fin n → UnitAddCircle) (h : ℝ) : Prop :=
  ∀ j : Probe h, |(∑ i, test h j (z i)) - n * ∫ y, test h j y ∂law| ≤ n*h^2/64

def risk (n : ℕ) (h : ℝ) :=
  ((count h:ℝ)+2) * ((n:ℝ) * (2*exp (2-n*(h^2/1024)^2)))

theorem likely (hh : 0 < h) (ht : h ≤ 1) (n : ℕ) :
    ∃ S : Set (Fin (n+1) → UnitAddCircle), MeasurableSet S ∧
      1-risk (n+1) h ≤ (sample law (n+1)).real S ∧ ∀ z ∈ S, accurate z h := by
  let f : Probe h → UnitAddCircle → UnitAddCircle → ℝ := fun j _ => test h j
  have hm (j : Probe h) : Measurable (Function.uncurry (f j)) :=
    (measurable_test h j).comp measurable_snd
  obtain ⟨S,hS,hmass,hacc⟩ := concentration (μ:=law) f hm
    (fun j _ y => small_test hh j y) (by positivity : 0 < h^2/1024) (by nlinarith)
    (by norm_num) (by norm_num : (0:ℝ) < 1) zero_le_one (fun j _ => second hh j) n
  refine ⟨S,hS,?_,fun z hz j => ?_⟩
  · simpa [risk,Probe] using hmass
  have hd := hacc z hz 0 j
  unfold deviation at hd
  dsimp only [f] at hd
  push_cast at hd ⊢
  linarith only [hd]

end NonLocalLib.Application.G7.Endpoint
