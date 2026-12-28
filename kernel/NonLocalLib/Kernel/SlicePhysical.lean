module

public import NonLocalLib.Kernel.SliceProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Exactly disintegrating the projected bond energy, including crossing bonds -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {e : ι → Body d} {r : ι → ℝ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w v₀ : Body d → V} {z : ℕ → Body d → V}

variable (P : Projection ι V)

def Projection.bond (e : ι → Body d) (s : ι → ℝ) (f : ℝ → ℝ)
    (w : Body d → V) (p : ι × Body d) : ℝ≥0∞ :=
  ENNReal.ofReal (f ((P.read (p.1,w (p.2+s p.1 • e p.1))-P.read (p.1,w p.2))^2/s p.1) / s p.1)

def Projection.energy (μ : Measure ι) (U : Set (Body d)) (e : ι → Body d) (s : ι → ℝ)
    (f : ℝ → ℝ) (w : Body d → V) : ℝ≥0∞ :=
  ∫⁻ i, (∫⁻ x in U, P.bond e s f w (i,x)) ∂μ

theorem Projection.meas_bond (H : Potential f a b) (he : Measurable e) (hr : Measurable r)
    (hz : Measurable w) : Measurable (P.bond e r f w) := by
  have h₁ : Measurable (fun p : ι × Body d => P.read (p.1,w (p.2+r p.1 • e p.1))) :=
    P.meas.comp (measurable_fst.prodMk (hz.comp (measurable_snd.add
      ((hr.comp measurable_fst).smul (he.comp measurable_fst)))))
  have h₂ := P.meas.comp ((measurable_fst (α := ι)).prodMk (hz.comp measurable_snd))
  exact ((H.measurable.comp (((h₁.sub h₂).pow_const 2).div (hr.comp measurable_fst))).div
    (hr.comp measurable_fst)).ennreal_ofReal

theorem action_ofReal (H : Potential f a b) (hh : 0 < h) [IsFiniteMeasure (volume.restrict D)]
    (hv : Measurable v) :
    ENNReal.ofReal (action D f h v) = ∫⁻ t in D, ENNReal.ofReal (rate f h v t) := by
  have hm : Measurable (rate f h v) :=
    (H.measurable.comp ((((hv.comp (measurable_id.add_const h)).sub hv).pow_const 2).div_const h)).div_const h
  refine ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall (H.rate_pos hh v))
  apply (integrable_const (μ := volume.restrict D) (b/h)).mono' hm.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (H.rate_pos hh v t)]
  exact div_le_div_of_nonneg_right (H.le (by positivity)) hh.le

theorem Projection.split_bond (H : Potential f a b) (hb : Bornology.IsBounded U)
    (h : ∀ i, ‖e i‖ = 1) (hr : ∀ i, 0 < r i) (hw : Measurable w) (p : ι × Body d) :
    ENNReal.ofReal (action (windowSet U e p) f (r p.1) (P.sectionAt e w p)) =
    sectionSum U e (P.bond e r f w) p := by
  have := window_finite hb h p
  rw [action_ofReal H (hr _) (P.section_meas e hw p),sectionSum]
  apply lintegral_congr
  intro t
  simp only [rate,sectionAt,bond,point,add_smul,add_assoc]

#print axioms Projection.meas_bond
#print axioms action_ofReal
#print axioms Projection.split_bond
end NonLocalLib.Kernel.SliceLimit
