module

public import NonLocalLib.Kernel.CellWeighted
public import NonLocalLib.Kernel.RadialScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Recovery by cell means for graph variation and graph Dirichlet energies -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology NonLocalLib.Kernel.CellAverage

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {u : X → ℝ} {p : ℕ} {δ ε s : ℝ} {η : ℝ → ℝ}

variable {S : Finset X}

def liftedPair (η : ℝ → ℝ) (ε : ℝ) (T : X → X) (p : ℕ) (f g : X → ℝ) (z : X × X) :=
  η (dist (T z.1) (T z.2) / ε) * ‖f z.1 - g z.2‖^p

theorem Profile.integrable_lift (h : Profile η) (he : 0 < ε) (hT : Measurable T)
    {f g : X → ℝ} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    Integrable (liftedPair η ε T p f g) (μ.prod μ) := by
  have hi := ((hf.comp_fst μ).sub (hg.comp_snd μ)).integrable_norm_pow'
  have hm : Measurable (fun z : X × X => η (dist (T z.1) (T z.2) / ε)) :=
    h.decreasing.measurable.comp (((hT.comp measurable_fst).dist
      (hT.comp measurable_snd)).div_const ε)
  refine (hi.const_mul (η 0)).mono' (hm.aestronglyMeasurable.mul
    hi.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  change ‖η (dist (T z.1) (T z.2) / ε) * ‖f z.1 - g z.2‖ ^ p‖ ≤ η 0 * ‖f z.1 - g z.2‖ ^ p
  rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg _) (by positivity))]
  exact mul_le_mul_of_nonneg_right (h.decreasing (by positivity)) (by positivity)

theorem Profile.jensen (h : Profile η) (he : 0 < ε)
    (ht : MeasurePreserving T μ ν) (hS : ∀ x, T x ∈ S)
    (hp : 1 ≤ p) (hu : MemLp u p μ) :
    (∫ z, pair η ε p (sample μ S T u) z ∂ν.prod ν) ≤
      ∫ z, liftedPair η ε T p u u z ∂μ.prod μ := by
  have hm := sample_mem (μ := μ) ν p u S T
  have hv := hm.comp_measurePreserving ht
  let v := sample μ S T u ∘ T
  let L := liftedPair η ε T p
  have ha := h.integrable_lift he ht.measurable hv hv
  have hb := h.integrable_lift he ht.measurable hu hv
  have hc := h.integrable_lift he ht.measurable hu hu
  rw [h.pull he ht hm]
  change (∫ z, L v v z ∂μ.prod μ) ≤ ∫ z, L u u z ∂μ.prod μ
  apply le_trans (b := ∫ z, L u v z ∂μ.prod μ)
  · rw [integral_prod_symm _ ha,integral_prod_symm _ hb]
    apply integral_mono ha.integral_prod_right hb.integral_prod_right
    intro y
    exact weighted hp hu ht.measurable hS (fun a => η (dist a (T y) / ε))
      (fun _ => v y) (fun _ => h.nonneg _)
  · rw [integral_prod _ hb,integral_prod _ hc]
    apply integral_mono hb.integral_prod_left hc.integral_prod_left
    intro x
    have b := weighted hp hu ht.measurable hS (fun a => η (dist (T x) a / ε))
      (fun _ => u x) (fun _ => h.nonneg _)
    simp only [liftedPair,Function.comp_apply,norm_sub_rev (u x)]
    exact b

/-- Construct the actual sampled competitor, not a piecewise-constant
competitor supplied by the continuum recovery statement. -/
theorem Profile.recovery (h : Profile η) (d : ℕ) (he : 0 < ε)
    (ht : MeasurePreserving T μ ν) (hS : ∀ x, T x ∈ S)
    (hp : 1 ≤ p) (hu : MemLp u p μ)
    (hδ : 0 ≤ δ) (hd : ∀ᵐ x ∂μ, dist x (T x) ≤ δ)
    (hq : 0 < fraction η (slack δ ε)) :
    energy η ν d p ε (sample μ S T u) ≤
      upper η (d+p) δ ε * energy η μ d p (outerRadius δ ε) u := by
  have hf : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hg : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  have hs := slack_pos δ ε
  have ho : 0 < outerRadius δ ε := by unfold outerRadius; positivity
  have hi := h.integrable_lift he ht.measurable hu hu
  have hr : fraction η (slack δ ε) * (∫ z, liftedPair η ε T p u u z ∂μ.prod μ) ≤
      ∫ z, pair η (outerRadius δ ε) p u z ∂μ.prod μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hi.const_mul _) (h.integrable ho hu)
    filter_upwards [hf.quasiMeasurePreserving.ae hd,hg.quasiMeasurePreserving.ae hd] with z hx hy
    obtain ⟨a,b⟩ := Transport.geometry z.1 z.2 hx hy
    have c := (h.both hs he
      (show 0 ≤ dist z.1 z.2 from dist_nonneg)
      (show 0 ≤ dist (T z.1) (T z.2) from dist_nonneg)
      (by linarith only [a,allowance hδ he]) (by linarith only [b,allowance hδ he])).2
    rw [liftedPair,pair,← mul_assoc]
    exact mul_le_mul_of_nonneg_right c (by positivity)
  have hle := (mul_le_mul_of_nonneg_left (h.jensen he ht hS hp hu) hq.le).trans hr
  have eq : (outerRadius δ ε/ε)^(d+p) * energy η μ d p (outerRadius δ ε) u =
      (∫ z, pair η (outerRadius δ ε) p u z ∂μ.prod μ) / ε^(d+p) := by
    rw [energy,div_pow]
    field_simp
  rw [upper,div_mul_eq_mul_div,eq,le_div_iff₀ hq,mul_comm,energy,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hle (by positivity)

#print axioms Profile.jensen
#print axioms Profile.recovery
end NonLocalLib.Kernel.RadialGraph
