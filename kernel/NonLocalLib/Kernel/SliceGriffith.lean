module

public import NonLocalLib.Kernel.SliceUniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Intrinsic one-dimensional Griffith energy on finite-energy functions -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

/-- Special bounded variation in the finite Griffith-energy class.
The derivative on D has an integrable density and finitely many
nonzero interior atoms, with no singular continuous contribution. -/
def FiniteSBV (D : Set ℝ) (u : ℝ → ℝ) := IntegrableOn u D ∧
  ∃ R : Derivative D u, IntegrableOn (fun t => R.g t) D

/-- The value is infinite if no such representation exists. Whenever
one exists it gives exactly the same number for every representative. -/
def griffith (D : Set ℝ) (a b : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ R : Derivative D u, ENNReal.ofReal (R.cost a b)

theorem Derivative.griffith_eq (R : Derivative D u) (hD : IsOpen D) (a b : ℝ) :
    griffith D a b u = ENNReal.ofReal
      (a * (∫ x in D, (R.g x)^2) + b * R.J.card) := by
  change (⨅ S : Derivative D u, ENNReal.ofReal (S.cost a b)) = ENNReal.ofReal (R.cost a b)
  exact le_antisymm (iInf_le _ R) (le_iInf fun S => by rw [R.cost_unique S hD])

theorem Data.griffith_lower (T : Data D f M A B s z u) (H : Potential f a b) :
    FiniteSBV D u ∧ (∀ᵐ x ∂volume.restrict D, |u x| ≤ M) ∧
    griffith D a b u ≤ ENNReal.ofReal (lowerLimit D f s z) := by
  obtain ⟨R,hR⟩ := T.derivative H
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
        exact (measure_mono T.inside).trans_lt measure_Ioo_lt_top⟩
  exact ⟨⟨T.input.integrable (by norm_num),R,
    ((Lp.memLp R.g).restrict D).integrable (by norm_num)⟩,
      T.limit_bound,(iInf_le _ R).trans (ENNReal.ofReal_le_ofReal hR)⟩

theorem ae_abs_bound {μ : Measure ℝ} (hv : Measurable v) (hM : 0 ≤ M)
    (he : eLpNorm v ∞ μ ≤ ENNReal.ofReal M) : ∀ᵐ x ∂μ, |v x| ≤ M := by
  rw [eLpNorm_exponent_top hv.aestronglyMeasurable,eLpNormEssSup_eq_essSup_eNorm] at he
  filter_upwards [ae_le_essSup (f := fun x => ‖v x‖ₑ) (μ := μ)] with x hx
  have h := (ENNReal.ofReal_le_ofReal_iff hM).mp
    (show ENNReal.ofReal ‖v x‖ ≤ ENNReal.ofReal M by rw [Real.norm_eq_abs,← Real.eNorm_eq_ofReal_abs]; exact hx.trans he)
  exact h

#print axioms Derivative.griffith_eq
#print axioms Data.griffith_lower
#print axioms ae_abs_bound
end NonLocalLib.Kernel.SliceLimit
