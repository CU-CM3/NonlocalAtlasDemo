module
public import NonLocalLib.Kernel.LineFill
public import NonLocalLib.Kernel.LayerEnds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A volume criterion for short chords
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)
open NonLocalLib.Kernel.Slicing

theorem lines_unpunctured {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [SFinite μ]
    {e : ι → Body d} (he : Measurable e) (hU : IsOpen U) (hi : includesDensityOne U) :
    ∀ᵐ p ∂μ.prod volume, unpunctured (windowSet U e p) := by
  have hall : ∀ᵐ p ∂μ.prod volume, ∀ a b : ℚ, (a:ℝ) < b →
      (∀ᵐ t : ℝ, t ∈ Ioo (a:ℝ) b → t ∈ windowSet U e p) →
      Icc (a:ℝ) b ⊆ windowSet U e p := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases hab : (a:ℝ) < b
    · exact (lines_fill (μ := μ) he hU hi hab).mono fun _ h _ => h
    exact .of_forall fun _ h => (hab h).elim
  filter_upwards [hall] with p hp x y r hxr hry hl hr
  obtain ⟨a,hxa,har⟩ := exists_rat_btwn hxr
  obtain ⟨b,hrb,hby⟩ := exists_rat_btwn hry
  refine hp a b (har.trans hrb) ?_ ⟨har.le,hrb.le⟩
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ r by simp [ae_iff]] with t ht h
  exact (lt_or_gt_of_ne ht).elim (fun l => hl ⟨hxa.trans h.1,l⟩)
    (fun l => hr ⟨l,h.2.trans hby⟩)

/-- The layer bound pays for a finite number of endpoints on almost
every line. Inclusion of all density-one points rules out zero-width
gaps. Neither connectedness nor convexity of the body is needed. -/
theorem ThinLayer.short (hl : ThinLayer U C) (hU : IsOpen U) (hi : includesDensityOne U) :
    shortChords U := by
  intro q hq
  let μ := volume.restrict (ball (0:Body d) 1)
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have h₁ := hl.ends_ae (μ := μ) (direction_meas q) (dir_unit hq) hU
  have h₂ := lines_unpunctured (μ := μ) (direction_meas q) hU hi
  filter_upwards [h₁,ae_restrict_of_ae h₂] with p hp h
  exact short_of_finite (window_open hU _ _) hp h

#print axioms lines_unpunctured
#print axioms ThinLayer.short

end NonLocalLib.Kernel.SliceLimit
