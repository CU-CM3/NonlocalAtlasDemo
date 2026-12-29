module
public import NonLocalLib.Kernel.MoveSlope
public import NonLocalLib.Kernel.MassLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sensitivity of the line energy to the origin and identification of both terms
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

variable {U V : Set ℝ} {β : ℝ}

def squareCost (U : Set ℝ) (f : ℝ → ℝ) := ∫⁻ x in U, ENNReal.ofReal ((f x)^2)

theorem sbv_cost (ho : IsOpen U) (hw : FiniteSBV U w) (ha : 0 ≤ a) (hb : 0 ≤ β)
    (hf : ∀ᵐ x ∂volume.restrict U, EssentialDerivAt w (f x) x) :
    ENNReal.ofReal a * squareCost U f + ENNReal.ofReal β * Measure.count (jumps U w) =
      griffith U a β w := by
  obtain ⟨hi,R,_⟩ := hw
  have hh : squareCost U f = ENNReal.ofReal (∫ x in U, (R.g x)^2) := by
    rw [squareCost,ofReal_integral_eq_lintegral_ofReal ((Lp.memLp R.g).restrict U).integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [hf,R.gradient ho hi] with t ht hu
    rw [slope_unique ht hu]
  rw [hh,R.jumps_eq ho hi,Measure.count_apply_finset,R.griffith_eq ho,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hb,← ENNReal.ofReal_mul ha,
    ENNReal.ofReal_add (mul_nonneg ha (integral_nonneg (fun _ => sq_nonneg _))) (by positivity)]

theorem sbv_translate (hU : IsOpen U) (hV : IsOpen V) (hw : FiniteSBV V g)
    (ha : 0 ≤ a) (hb : 0 ≤ β) (hf : ∀ᵐ x ∂volume.restrict U, EssentialDerivAt w (f x) x)
    (hs : ∀ t, t ∈ V ↔ b+t ∈ U) (hg : ∀ t, g t = w (b+t)) :
    ENNReal.ofReal a * squareCost U f + ENNReal.ofReal β * Measure.count (jumps U w) =
      griffith V a β g := by
  have hm : MeasurePreserving (fun t => b+t) (volume.restrict V) (volume.restrict U) := by
    rw [show V = (fun t => b+t) ⁻¹' U from Set.ext hs]
    exact (measurePreserving_add_left volume b).restrict_preimage hU.measurableSet
  have hh : ∀ᵐ t ∂volume.restrict V, EssentialDerivAt g (f (b+t)) t :=
    (hm.quasiMeasurePreserving.tendsto_ae.eventually hf).mono fun t ht => slope_translate b t ht hg
  have hx : squareCost V (fun t => f (b+t)) = squareCost U f :=
    hm.lintegral_comp_emb (MeasurableEquiv.addLeft b).measurableEmbedding
      (fun x => ENNReal.ofReal (f x ^ 2))
  rw [← sbv_cost hV hw ha hb hh,hx,jump_mass_change hs hg]

#print axioms sbv_cost
#print axioms sbv_translate

end NonLocalLib.Kernel.Slicing
