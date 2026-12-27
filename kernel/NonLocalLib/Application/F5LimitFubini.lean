module

public import NonLocalLib.Application.F5LimitFrame
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slicing Lebesgue measure in the fixed limiting frame
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}
variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
local notation "μH" => (volume : Measure H)
local notation "prodV" => (Measure.prod (volume : Measure H) (volume : Measure ℝ))

theorem Frame.slicing (h : Frame e L) :
    ∃ κ > (0:ℝ), ∀ f : X → ℝ, Integrable f vol →
      (∫ y : H, ∫ t : ℝ, f (L y + t • e)) = κ * ∫ z, f z := by
  let Φ := h.chart
  let μ := (prodV).map Φ
  have : μ.IsAddHaarMeasure := Φ.isAddHaarMeasure_map prodV
  let c := Measure.addHaarScalarFactor μ vol
  have pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ vol
  have eq : μ = (c:ℝ≥0∞) • vol := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨(c:ℝ),pos,fun f hf => ?_⟩
  have hi : Integrable f μ := by
    rw [eq]
    exact hf.smul_measure ENNReal.coe_ne_top
  have hm := Φ.continuous.measurable
  have hj := hi.comp_measurable hm
  change (∫ y : H, ∫ t : ℝ, (f ∘ Φ) (y,t)) = _
  rw [← integral_prod _ hj]
  have hmap : (∫ z, f z ∂μ) = (∫ z, (f ∘ Φ) z ∂prodV) :=
    integral_map hm.aemeasurable hi.aestronglyMeasurable
  rw [← hmap,eq,integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul]

theorem line_shift (ha : 0 < a) (hb : 0 < b) (d : ℝ) (f : ℝ → ℝ) :
    (∫ t, f ((a*t-d)/b)) = (b/a) * ∫ t, f t := by
  have eq (t : ℝ) : (a*t-d)/b = (a/b)*t + (-d/b) := by ring
  simp_rw [eq]
  have hi := (volume : Measure ℝ).integral_comp_smul_of_nonneg
    (fun t => f (t+(-d/b))) (a/b) (hR:=by positivity)
  simpa only [smul_eq_mul,Module.finrank_self,pow_one,inv_div,
    integral_add_right_eq_self] using hi

end NonLocalLib.Application.F5.Passage
