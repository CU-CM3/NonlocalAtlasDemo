module

public import NonLocalLib.Application.H9ContinueErrorInversion
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H9 · Measurability of the inverse Laplace operator at variable time
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

open MeasureTheory

variable {D : ℝ → E} {T ξ q : ℝ}

omit [NormedSpace ℂ E] in
theorem varying_integral [NormedSpace ℝ E]
    {U : ℝ → Set ℝ} {G : ℝ × ℝ → E} {S : Set ℝ}
    (hs : MeasurableSet S) (hu : MeasurableSet {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ U p.1})
    (hm : ∀ s, MeasurableSet (U s)) (hc : ContinuousOn G {p | p.1 ∈ S ∧ p.2 ∈ U p.1}) :
    AEStronglyMeasurable (fun s => ∫ r in U s, G (s,r)) (volume.restrict S) := by
  let V := {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ U p.1}
  have ha : AEStronglyMeasurable (V.indicator G) ((volume.restrict S).prod volume) :=
    (aestronglyMeasurable_indicator_iff hu).mpr (hc.aestronglyMeasurable hu)
  apply ha.integral_prod_right'.congr
  filter_upwards [ae_restrict_mem hs] with s h
  rw [← integral_indicator (hm s)]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ U s
  · rw [indicator_of_mem (show (s,r) ∈ V from ⟨h,hr⟩),indicator_of_mem hr]
  rw [indicator_of_notMem (show (s,r) ∉ V from fun he => hr he.2),indicator_of_notMem hr]

theorem measured_contour (hθ : 0 < θ) (hc : ContinuousOn F (sectorPoints θ)) (T : ℝ) :
    AEStronglyMeasurable (fun s => fullContour (T-s) (T-s)⁻¹ θ F)
      (volume.restrict (Ioo 0 T)) := by
  let V := {p : ℝ × ℝ | p.1 ∈ Ioo 0 T ∧ p.2 ∈ Ioi (T-p.1)⁻¹}
  let U := {p : ℝ × ℝ | p.1 ∈ Ioo 0 T ∧ p.2 ∈ Icc (-θ) θ}
  have hm : MeasurableSet V :=
    (measurable_fst measurableSet_Ioo).inter
      (measurableSet_lt ((measurable_const.sub measurable_fst).inv) measurable_snd)
  have hn : MeasurableSet U := (measurable_fst measurableSet_Ioo).inter
    (measurable_snd measurableSet_Icc)
  have hrad (φ : ℝ) (hφ : |φ| ≤ θ) :
      ContinuousOn (fun p : ℝ × ℝ => radial (T-p.1) φ F p.2) V := by
    have he : Continuous (fun p : ℝ × ℝ => point p.2 φ) := by unfold point; fun_prop
    have hf : ContinuousOn (fun p : ℝ × ℝ => F (point p.2 φ)) V :=
      hc.comp he.continuousOn fun p hp =>
        ⟨p.2,φ,(inv_pos.mpr (sub_pos.mpr hp.1.2)).trans hp.2,hφ,rfl⟩
    unfold radial
    refine continuousOn_const.smul (Continuous.continuousOn ?_ |>.smul hf)
    fun_prop
  have hpair : ContinuousOn (fun p : ℝ × ℝ => paired (T-p.1) θ F p.2) V :=
    (hrad θ (by simp [abs_of_pos hθ])).sub (hrad (-θ) (by simp [abs_of_pos hθ]))
  have hcirc : ContinuousOn (fun p : ℝ × ℝ => circular (T-p.1) (T-p.1)⁻¹ F p.2) U := by
    have hi : ContinuousOn (fun p : ℝ × ℝ => (T-p.1)⁻¹) U :=
      (continuous_const.sub continuous_fst).continuousOn.inv₀
        (fun _ hp => (sub_pos.mpr hp.1.2).ne')
    have he : ContinuousOn (fun p : ℝ × ℝ => point (T-p.1)⁻¹ p.2) U := by
      unfold point direction
      fun_prop
    have hf : ContinuousOn (fun p : ℝ × ℝ => F (point (T-p.1)⁻¹ p.2)) U :=
      hc.comp he fun p hp => ⟨_,p.2,inv_pos.mpr (sub_pos.mpr hp.1.2),abs_le.mpr hp.2,rfl⟩
    unfold circular
    exact (he.mul continuousOn_const).smul
      ((((continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn).mul he).cexp.smul hf)
  exact aestronglyMeasurable_const.smul
    ((varying_integral (U := fun s => Ioi (T-s)⁻¹) measurableSet_Ioo hm
      (fun _ => measurableSet_Ioi) hpair).add
      (varying_integral (U := fun _ => Icc (-θ) θ) measurableSet_Ioo hn
        (fun _ => measurableSet_Icc) hcirc))

#print axioms measured_contour

end NonLocalLib.Application.H9Continue
