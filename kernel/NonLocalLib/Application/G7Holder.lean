module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Collapse
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Failure of every fixed positive exponent on good samples
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

variable {n : ℕ} {h α C : ℝ} {z : Fin n → UnitAddCircle}

def estimate (z : Fin n → UnitAddCircle) (h α C : ℝ) (u : Vert n → ℝ) : Prop :=
  ∀ i j, |u i-u j| ≤ C*(dist (posn z i) (posn z j)^α+h^α)

theorem violates (ha : 0 < α) (hc : 0 < C) (hr : Regular z h) (he : error n h < 1/4)
    (ht : C*(h^α+h^α) < 1/4) {u : Vert n → ℝ} (hu : equation z h u) :
    ¬estimate z h α C u := by
  intro hb
  obtain ⟨i,hi⟩ := hr.net (loc false)
  have hp := hb (.inr i) (.inl false)
  rw [(data z hu).1,sub_zero] at hp
  change |free u i| ≤ C*(dist (z i) (loc false)^α+h^α) at hp
  have hq := mul_le_mul_of_nonneg_left (add_le_add_left
    (Real.rpow_le_rpow dist_nonneg hi ha.le) (h^α)) hc.le
  linarith [le_abs_self (free u i),(abs_le.mp (hr.close u hu i)).1]

theorem holder_zero {w : ℕ → ℝ} (H : Regime w) (ha : 0 < α) (C : ℝ) :
    Tendsto (fun n => C*((w n)^α+(w n)^α)) atTop (𝓝 0) := by
  have he := (Real.continuousAt_rpow_const 0 α (.inr ha.le)).tendsto.comp H.shrinks
  simpa [Real.zero_rpow ha.ne'] using (he.add he).const_mul C

theorem eventual_failure {w : ℕ → ℝ} (H : Regime w) (ha : 0 < α) (hc : 0 < C) :
    ∀ᵐ x ∂iid, ∀ᶠ n in atTop, ∀ u, equation (first n x) (w n) u →
      ¬estimate (first n x) (w n) α C u := by
  filter_upwards [eventually_regular H] with x hx
  have ht : (0:ℝ) < 1/4 := by norm_num
  filter_upwards [hx,(error_zero H).eventually (gt_mem_nhds ht),
    (holder_zero H ha C).eventually (gt_mem_nhds ht)] with n hn he hr
  exact fun _ hu => violates ha hc hn.2 he hr hu

end NonLocalLib.Application.G7.Endpoint
