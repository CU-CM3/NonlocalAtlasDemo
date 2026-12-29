module
public import NonLocalLib.Kernel.ChartDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-valued disintegration with integrability on almost every line
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

def lineIntegral (J : Set E) (e : E) (f : E → ℝ) (z : Screen e) :=
  ∫ t, f (point e z t) ∂fiber J e z

theorem Oriented.lines_integrable (h : Oriented k J N) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) {f : E → ℝ} (hf : Measurable f)
    (hi : Integrable f (projected k J N e)) :
    ∀ᵐ z : Screen e ∂volume, Integrable (fun t => f (point e z t)) (fiber J e z) := by
  obtain ⟨hm,hs⟩ := h.disintegrate hd he hf.norm.ennreal_ofReal
  have hh := ae_lt_top' hm (hs.trans_lt ((hasFiniteIntegral_iff_norm f).mp hi.2)).ne
  filter_upwards [hh] with z hz
  exact ⟨(hf.comp (isometry_point he z).continuous.measurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).mpr hz⟩

theorem Oriented.positive_part (h : Oriented k J N) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) {f : E → ℝ} (hf : Measurable f)
    (hi : Integrable f (projected k J N e)) :
    let F := fun z => (accumulate J e (fun x => ENNReal.ofReal (f x)) z).toReal
    Integrable F volume ∧
    (∫ z, F z) = (∫⁻ x, ENNReal.ofReal (f x) ∂projected k J N e).toReal := by
  obtain ⟨hm,hs⟩ := h.disintegrate hd he hf.ennreal_ofReal
  have ht := hs.trans_lt ((lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
    (le_abs_self (f x)))).trans_lt (show (∫⁻ x, ENNReal.ofReal |f x| ∂projected k J N e) < ∞ by
      simpa only [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm f).mp hi.2))
  exact ⟨integrable_toReal_of_lintegral_ne_top hm ht.ne,
    (integral_toReal hm (ae_lt_top' hm ht.ne)).trans (congrArg ENNReal.toReal hs)⟩

theorem Oriented.signed (h : Oriented k J N) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) {f : E → ℝ} (hf : Measurable f)
    (hi : Integrable f (projected k J N e)) :
    Integrable (lineIntegral J e f) volume ∧
    (∫ z, lineIntegral J e f z) = ∫ x, f x ∂projected k J N e := by
  obtain ⟨hp,ep⟩ := h.positive_part hd he hf hi
  obtain ⟨hn,en⟩ := h.positive_part hd he hf.neg hi.neg
  have ha : lineIntegral J e f =ᵐ[volume]
      fun z => (accumulate J e (fun x => ENNReal.ofReal (f x)) z).toReal -
        (accumulate J e (fun x => ENNReal.ofReal (-f x)) z).toReal := by
    filter_upwards [h.lines_integrable hd he hf hi] with z hz
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hz
  simp only [Pi.neg_apply] at hn en
  refine ⟨(hp.sub hn).congr ha.symm,?_⟩
  rw [integral_congr_ae ha,integral_sub hp hn,ep,en,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]

#print axioms Oriented.lines_integrable
#print axioms Oriented.positive_part
#print axioms Oriented.signed

end NonLocalLib.Kernel.Slicing
