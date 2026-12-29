module
public import NonLocalLib.Kernel.SliceReadBound
public import NonLocalLib.Kernel.SliceRetainedAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bound from a bounded limit without a common bound on competitors
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
variable {w : Body d → V} {z : ℕ → Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

variable [BorelSpace V] [SecondCountableTopology V]

theorem Projection.paired_lower (H : Potential f a b)
    (hq : ‖q‖ = 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hn : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M) :
    P.insideCost (bondMeasure d C J) (direction q) U a b w ≤
      liminf (fun n => P.paired U C J f (δ n) (z n)) atTop := by
  let Q := P.capRead hM
  have hl (n : ℕ) := P.cap_paired (w := z n) (U := U) H hM (hd n) hC hn
  refine le_trans ?_ (liminf_le_liminf (Eventually.of_forall hl))
  rw [insideCost,← P.capRead_exact hM hm]
  let μ := bondMeasure d C J
  have : IsFiniteMeasure μ := weight_finite d hC hK hJ
  let e := direction q
  have he := direction_meas q
  have h := dir_unit hq
  let D := windowSet U e
  let s := fun (p : Body d × Body d) (n : ℕ) => δ n*radius p.1
  let y := fun p n => copyBack (D p) (s p n) (Q.sequenceAt e z p n)
  let E := sliceEnergy D f s y
  have h₀ (n : ℕ) : Measurable (Q.retained U e (fun i => δ n*radius i) f (z n)) :=
    Q.meas_retained H hU.measurableSet he (measurable_const.mul radius_meas) (hz n)
  have h₁ (n : ℕ) : E n = sectionSum U e (Q.retained U e (fun i => δ n*radius i) f (z n)) :=
    funext fun p => Q.split_retained H hU hb h (fun i => mul_pos (hd n) (radius_pos i)) (hz n) p
  have h₂ (n : ℕ) : Measurable (E n) := by
    rw [h₁]
    exact SliceLimit.section_meas he hU (h₀ n)
  have h₃ (n : ℕ) : (P.capRead hM).paired U C J f (δ n) (z n) =
      ∫⁻ p, E n p ∂lineMeasure μ e := by
    rw [h₁,section_change he h hU (h₀ n)]
    exact (Q.paired_eq H (hd n) hU.measurableSet C hj q (hz n)).symm
  simp_rw [h₃]
  rcases lt_or_eq_of_le (le_top :
    liminf (fun n => ∫⁻ p, E n p ∂lineMeasure μ e) atTop ≤ ∞) with hL|hL
  case inr => exact le_top.trans_eq hL.symm
  have h₄ (n : ℕ) : sliceError D y (Q.sectionAt e w) n =
      sliceError D (Q.sequenceAt e z) (Q.sectionAt e w) n := by
    funext p
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (window_open hU e p).measurableSet] with t ht'
    simp only [Pi.sub_apply,y,copyBack_mem ht']
  have h₅ (n : ℕ) : Measurable (sliceError D y (Q.sectionAt e w) n) := by
    rw [h₄]
    exact SliceLimit.section_meas he hU (Q.mismatch_meas (hz n) hw)
  have h₆ : Tendsto (fun n => ∫⁻ p, sliceError D y (Q.sectionAt e w) n p ∂lineMeasure μ e)
      atTop (𝓝 0) := by
    simp_rw [h₄]
    exact Q.limit_error he h hU hw hz (fun n => ((hz n).sub hw).aestronglyMeasurable) hv
  have hy (p) (n) : Measurable (y p n) :=
    copyBack_meas (window_open hU e p).measurableSet _ (Q.section_meas e (hz n) p)
  have hb' (p) (n) : eLpNorm (y p n) ∞ (volume.restrict (D p)) ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top (hy p n).aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem (window_open hU e p).measurableSet] with t h'
    dsimp only [y]
    rw [copyBack_mem (show t ∈ D p from h')]
    exact P.capRead_le hM _ _
  have ht' (p) : Tendsto (s p) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const (radius p.1)
  exact (family_lower H (window_open hU e) (window_finite hb h)
    (fun p n => mul_pos (hd n) (radius_pos p.1)) ht' hy (Q.limit_mem he h hU hw hu)
    hM (Eventually.of_forall hb') h₅ h₂ h₆ hL).2.le

#print axioms Projection.paired_lower

end NonLocalLib.Kernel.SliceLimit
