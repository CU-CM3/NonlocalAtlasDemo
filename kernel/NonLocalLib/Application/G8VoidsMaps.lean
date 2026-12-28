module

public import NonLocalLib.Application.G8VoidsDyadic
public import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The empirical measure and essential displacement of every transport
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} {T : E → E} {r : ℝ} {n N : ℕ} {z : ℕ → E}

def empirical (z : ℕ → E) (n : ℕ) : Measure E :=
  (n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (z i)

def displacement (μ : Measure E) (T : E → E) :=
  essSup (fun x => ENNReal.ofReal (dist (T x) x)) μ

omit [MetricSpace E] [BorelSpace E] in
theorem empirical_ae [MeasurableSingletonClass E] (z : ℕ → E) (n : ℕ) :
    ∀ᵐ x ∂empirical z n, ∃ i < n, x = z i := by
  rw [ae_iff,empirical,smul_apply,sum_apply]
  suffices h : ∑ i ∈ Finset.range n,
      Measure.dirac (z i) {x | ¬∃ j < n, x = z j} = 0 by rw [h,smul_zero]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Measure.dirac_apply]
  apply indicator_of_notMem
  intro h
  exact h ⟨i,Finset.mem_range.mp hi,rfl⟩

theorem distance_bound {X : Type*} {Z : ℕ → X → E} {ω : X}
    (hh : uncovered μ Z N r ω ≠ 0) (hn : n ≤ N)
    (ht : MeasurePreserving T μ (empirical (fun i => Z i ω) n)) :
    ENNReal.ofReal r ≤ displacement μ T := by
  by_contra! h
  apply hh
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ht.quasiMeasurePreserving.ae (empirical_ae _ _),
    ENNReal.ae_le_essSup (μ := μ) (fun x => ENNReal.ofReal (dist (T x) x))] with x hx he
  obtain ⟨i,hi,hi'⟩ := hx
  have hd : dist (T x) x < r := by
    by_contra! hr
    exact h.not_ge ((ENNReal.ofReal_le_ofReal hr).trans he)
  apply indicator_of_notMem
  exact fun hy => (void_iff.mp hy) i (hi.trans_le hn) (hi' ▸ (mem_ball.mpr hd))

end NonLocalLib.Application.G8.Voids
