module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Sequence
public import NonLocalLib.Application.G7Risk
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Borel–Cantelli for the entire nested sequence
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

open G7Sampling

theorem bound_sample (h : ℝ) (n : ℕ) :
    ∃ B : Set (Fin n → UnitAddCircle), MeasurableSet B ∧
      (sample law n).real B ≤ 1/(n:ℝ)^2 ∧ ∀ z ∉ B, ready n h → accurate z h := by
  by_cases hr : ready n h
  · cases n with
    | zero => have := hr.2.2.1; norm_num at this
    | succ n =>
      obtain ⟨S,hS,hp,ha⟩ := likely hr.1 hr.2.1 n
      refine ⟨Sᶜ,hS.compl,?_,fun z hz _ => ha z (not_not.mp hz)⟩
      rw [measureReal_compl hS,probReal_univ]
      linarith [inverse_square hr]
  exact ⟨∅,MeasurableSet.empty,by simp,fun _ _ h' => False.elim (hr h')⟩

theorem bound_rows (h : ℕ → ℝ) (n : ℕ) :
    ∃ B : Set Sequence, iid B ≤ ENNReal.ofReal (1/(n:ℝ)^2) ∧
      ∀ x ∉ B, ready n (h n) → accurate (first n x) (h n) := by
  obtain ⟨S,hS,hm,ha⟩ := bound_sample (h n) n
  refine ⟨(first n) ⁻¹' S,?_,fun x hx => ha _ hx⟩
  rw [(marginal n).measure_preimage hS.nullMeasurableSet]
  have hv := ENNReal.ofReal_le_ofReal hm
  rwa [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hv

theorem eventually_accurate {h : ℕ → ℝ} (H : Regime h) :
    ∀ᵐ x ∂iid, ∀ᶠ n in atTop, accurate (first n x) (h n) := by
  choose B hm ha using bound_rows h
  have hf : ∑' n, iid (B n) ≠ ∞ := by
    have ht := tsum_le_tsum hm
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (Real.summable_one_div_nat_pow.mpr (by decide))] at ht
    exact ne_of_lt (lt_of_le_of_lt ht ENNReal.ofReal_lt_top)
  filter_upwards [ae_eventually_notMem hf] with x hx
  filter_upwards [hx,prepared H] with n hn hr
  exact ha n x hn hr

end NonLocalLib.Application.G7.Endpoint
