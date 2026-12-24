module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-!
# The backward test in nonlinear diffusion

For an integrable Hilbert-valued flux the integral over ordered time
pairs is exactly half the squared norm of the total flux. Time may be
restricted to any finite interval. The diagonal is null for an atomless
measure, so no time differentiability of the flux is required.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
namespace NonLocalLib.Kernel.Oleinik

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {τ : Measure ℝ} [SFinite τ] [NullSingletonClass τ] {g : ℝ → H}

def ordered (g : ℝ → H) (z : ℝ × ℝ) : ℝ :=
  if z.1 < z.2 then ⟪g z.1, g z.2⟫ else 0

theorem off_diagonal (τ : Measure ℝ) [SFinite τ] [NullSingletonClass τ] :
    ∀ᵐ z ∂τ.prod τ, z.1 ≠ z.2 := by
  apply (Measure.ae_prod_iff_ae_ae
    (p := fun z : ℝ × ℝ => z.1 ≠ z.2)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  refine Eventually.of_forall fun t => ?_
  rw [ae_iff]
  convert measure_singleton (μ := τ) t using 2
  ext s
  simp [eq_comm]

omit [CompleteSpace H] [SFinite τ] [NullSingletonClass τ] in
theorem pair_integrable (hg : Integrable g τ) :
    Integrable (fun z : ℝ × ℝ => ⟪g z.1, g z.2⟫) (τ.prod τ) := by
  apply (hg.norm.mul_prod hg.norm).mono'
  · exact hg.aestronglyMeasurable.comp_fst.inner hg.aestronglyMeasurable.comp_snd
  · exact Eventually.of_forall fun z => norm_inner_le_norm _ _

omit [CompleteSpace H] [SFinite τ] [NullSingletonClass τ] in
theorem ordered_integrable (hg : Integrable g τ) : Integrable (ordered g) (τ.prod τ) := by
  refine ((pair_integrable hg).indicator (measurableSet_lt measurable_fst measurable_snd)).congr ?_
  exact Eventually.of_forall fun z => by simp [Set.indicator_apply, ordered]

theorem half_square (hg : Integrable g τ) :
    (∫ z, ordered g z ∂τ.prod τ) = ‖∫ t, g t ∂τ‖^2 / 2 := by
  have hi := ordered_integrable hg
  have half : (∫ z, ordered g z ∂τ.prod τ) + (∫ z, ordered g z.swap ∂τ.prod τ) =
      (∫ z, ⟪g z.1, g z.2⟫ ∂τ.prod τ) := by
    have his : Integrable (fun z : ℝ × ℝ => ordered g z.swap) (τ.prod τ) := hi.swap
    rw [← integral_add hi his]
    apply integral_congr_ae
    filter_upwards [off_diagonal τ] with z hz
    rcases lt_or_gt_of_ne hz with h | h
    · simp [ordered,h,h.not_gt]
    · simp [ordered,h,h.not_gt,real_inner_comm (g z.1) (g z.2)]
  have full : (∫ z, ⟪g z.1, g z.2⟫ ∂τ.prod τ) = ‖∫ t, g t ∂τ‖^2 := by
    rw [integral_prod _ (pair_integrable hg)]
    calc
      _ = (∫ t, ⟪∫ s, g s ∂τ, g t⟫ ∂τ) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => (integral_inner (𝕜 := ℝ) hg (g t)).trans
          (real_inner_comm _ _)
      _ = _ := by rw [integral_inner hg, real_inner_self_eq_norm_sq]
  rw [integral_prod_swap, full] at half
  linarith

/-- Write the ordered integral as the original future-time test. -/
theorem backward (hg : Integrable g τ) :
    (∫ t, ⟪g t, ∫ s in Ioi t, g s ∂τ⟫ ∂τ) = ‖∫ t, g t ∂τ‖^2 / 2 := by
  rw [← half_square hg, integral_prod _ (ordered_integrable hg)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  change ⟪g t, ∫ s in Ioi t, g s ∂τ⟫ = ∫ s, ordered g (t,s) ∂τ
  rw [← integral_inner (𝕜 := ℝ) (hg.integrableOn (s := Ioi t)) (g t)]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by simp [Set.indicator_apply, ordered]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ} {P : ℝ → ℝ}

def pairing (P : ℝ → ℝ) (u v : X → ℝ) (x : X) :=
  (u x - v x) * (P (u x) - P (v x))

/-- The weak backward identity forces coincidence almost everywhere
and vanishing of the integrated flux. The scalar law need not be smooth. -/
theorem unique (hp : StrictMono P) (hg : Integrable g τ)
    (h : Integrable (pairing P u v) μ)
    (weak : (∫ x, pairing P u v x ∂μ) +
      (∫ t, ⟪g t, ∫ s in Ioi t, g s ∂τ⟫ ∂τ) = 0) :
    u =ᵐ[μ] v ∧ (∫ t, g t ∂τ) = 0 := by
  have hnn : 0 ≤ᵐ[μ] pairing P u v := by
    refine Eventually.of_forall fun x => ?_
    rcases le_total (v x) (u x) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hp.monotone hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (hp.monotone hle))
  rw [backward hg] at weak
  have hz : (∫ x, pairing P u v x ∂μ) = 0 := by
    linarith [integral_nonneg_of_ae hnn, sq_nonneg ‖∫ t, g t ∂τ‖]
  constructor
  · filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn h).mp hz] with x hx
    change (u x - v x) * (P (u x) - P (v x)) = 0 at hx
    exact (mul_eq_zero.mp hx).elim sub_eq_zero.mp fun e => hp.injective (sub_eq_zero.mp e)
  · have : ‖∫ t, g t ∂τ‖^2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)

end NonLocalLib.Kernel.Oleinik
