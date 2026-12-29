module
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Converting a lower bound for extended energies to a finite real one
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open Filter Topology Set
open scoped ENNReal NNReal

theorem real_energy {J : ℝ≥0∞} {u : ℕ → ℝ} {C : ℝ}
    (hn : ∀ n, 0 ≤ u n) (hc : ∀ n, u n ≤ C)
    (h : J ≤ liminf (fun n => ENNReal.ofReal (u n)) atTop) :
    J < ∞ ∧ J.toReal ≤ liminf u atTop := by
  have hu : IsBoundedUnder (· ≤ ·) atTop u := ⟨C,eventually_map.mpr (Eventually.of_forall hc)⟩
  have hv : IsCoboundedUnder (· ≥ ·) atTop u := hu.isCoboundedUnder_ge
  have hl : J ≤ ENNReal.ofReal (liminf u atTop) := by
    refine h.trans (liminf_le_of_le (by isBoundedDefault) ?_)
    intro t ht
    obtain ⟨n,hh⟩ := ht.exists
    have hf : t ≠ ∞ := (hh.trans_lt ENNReal.ofReal_lt_top).ne
    have he : t.toReal ≤ liminf u atTop := le_liminf_of_le hv
      (ht.mono fun i hi => ENNReal.toReal_le_of_le_ofReal (hn i) hi)
    exact (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal he)
  exact ⟨hl.trans_lt ENNReal.ofReal_lt_top,
    ENNReal.toReal_le_of_le_ofReal (le_liminf_of_le hv (Eventually.of_forall hn)) hl⟩

#print axioms real_energy

end NonLocalLib.Kernel.Slicing
