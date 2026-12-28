module

public import NonLocalLib.Kernel.SliceUpperExit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # One projected upper estimate, usable with either scalar or vector displacements -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ} {e : ι → Body d} {r : ι → ℝ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {K C : ℝ}


theorem section_upper (P : Projection ι V) (H : Potential f a b) (ht : ∀ s ≥ 0, f s ≤ a*s)
    (hU : IsOpen U) (hv : Convex ℝ U) (hb : ∀ x ∈ U, ‖x‖ ≤ K)
    (h : ∀ i, ‖e i‖ = 1) (hr : ∀ i, 0 < r i) (hw : Measurable w)
    (p : ι × Body d) (hs : FiniteSBV (windowSet U e p) (P.sectionAt e w p)) :
    sectionSum U e (P.bond e r f w) p ≤
      griffith (windowSet U e p) a b (P.sectionAt e w p) + exitCost b K e p := by
  have hc : Bornology.IsBounded U := isBounded_iff_forall_norm_le.mpr ⟨K,hb⟩
  rw [← P.split_bond H hc h hr hw]
  rcases (windowSet U e p).eq_empty_or_nonempty with he | hn
  · simp [he,action]
  obtain ⟨hi,R,_⟩ := hs
  have ho := window_open hU e p
  have hl := upper_interval R H ht ho (window_connected hv e p) (window_limits hb h p)
    (P.section_meas e hw p) hi (hr p.1)
  rw [R.griffith_eq ho]
  refine (ENNReal.ofReal_le_ofReal hl).trans ?_
  exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl (exit_lower hb h hn b))

def Projection.sliceInput (P : Projection ι V) (μ : Measure ι) (e : ι → Body d)
    (U : Set (Body d)) (a b : ℝ) (w : Body d → V) : Prop :=
  (∀ᵐ p ∂lineMeasure μ e, FiniteSBV (windowSet U e p) (P.sectionAt e w p)) ∧
    (∫⁻ p, griffith (windowSet U e p) a b (P.sectionAt e w p) ∂lineMeasure μ e) < ∞

theorem Projection.integral_upper [IsFiniteMeasure μ] (P : Projection ι V)
    (H : Potential f a b) (ht : ∀ s ≥ 0, f s ≤ a*s)
    (hU : IsOpen U) (hv : Convex ℝ U) (hb : Bornology.IsBounded U)
    (he : Measurable e) (h : ∀ i, ‖e i‖ = 1)
    (hw : Measurable w) (hs : P.sliceInput μ e U a b w) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ r : ι → ℝ, Measurable r → (∀ i, 0 < r i) →
      P.energy μ U e r f w ≤ B := by
  obtain ⟨L,hL⟩ := hb.exists_norm_le
  refine ⟨_,ENNReal.add_lt_top.mpr ⟨hs.2,exit_finite (μ := μ) he h b L⟩,?_⟩
  intro s hm hp
  rw [energy,← section_change he h hU (P.meas_bond H he hm hw),
    ← lintegral_add_right _ (exit_meas he b L)]
  apply lintegral_mono_ae
  filter_upwards [hs.1] with p hS
  exact section_upper P H ht hU hv hL h hp hw p hS

#print axioms section_upper
#print axioms Projection.integral_upper
end NonLocalLib.Kernel.SliceLimit
