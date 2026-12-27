module

public import NonLocalLib.Application.E6CylinderBarriers
public import NonLocalLib.Application.E6ChangeConstants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The elliptic resolvent on a bounded domain
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : Space E → ℝ}
local notation "ν₀" => μ.restrict Ω

open NonLocalLib.Kernel SignTest
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {h B c : ℝ} {U V : chamber μ Ω hσ}
  {f g r s : E → ℝ}

open OrderGap ImplicitFlow E6StepMoment
variable [Nontrivial E] {hb : Bornology.IsBounded Ω} {m : ℝ}

open E6Continue.Clock (mu mu_pos)

omit [Nontrivial E] [BorelSpace E] [MeasurableSpace E] in
theorem exterior (hu : Core Ω u) (z : E × ℝ) (hz : z.1 ∉ Ω) : field σ u z = 0 := by
  have hx : WithLp.toLp 2 z ∉ tsupport (fderiv ℝ u) :=
    fun hx => hz (hu.lateral _ (tsupport_fderiv_subset ℝ hx))
  rw [field,_root_.gradient,image_eq_zero_of_notMem_tsupport hx,map_zero,smul_zero]

omit [Nontrivial E] in
/-- The ambient L² pairing is exactly the cylinder integral on the
generating tests. No exterior contribution is included. -/
theorem weighted (a b : tests Ω) :
    ⟪embed μ Ω hσ a,embed μ Ω hσ b⟫ =
      ∫ z in {z : E × ℝ | z.1 ∈ Ω}, z.2^(1-σ) *
        ⟪∇ a.val (WithLp.toLp 2 z), ∇ b.val (WithLp.toLp 2 z)⟫ ∂μ.prod vertical := by
  have ha : Core Ω a.val := a.property
  have hb' : Core Ω b.val := b.property
  change ⟪lift μ hσ ha,lift μ hσ hb'⟫ = _
  rw [L2.inner_def]
  trans ∫ z, ⟪field σ a.val z,field σ b.val z⟫ ∂μ.prod vertical
  · apply integral_congr_ae
    filter_upwards [lift_ae (μ := μ) hσ ha,lift_ae (μ := μ) hσ hb'] with z hz hz'
    rw [hz,hz']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {z : E × ℝ | z.1 ∈ Ω})
    (f := fun z => ⟪field σ a.val z,field σ b.val z⟫)
    (fun z hz => by rw [exterior ha z hz,inner_zero_left])]
  have hpos : ∀ᵐ z ∂μ.prod vertical, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  apply integral_congr_ae
  filter_upwards [hpos.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
  rw [field,field,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,weight,
    Real.sq_sqrt (Real.rpow_nonneg hz.le _)]

omit [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem essential (hg : MemLp g ∞ ν₀) : Cap ν₀ g (eLpNorm g ∞ ν₀).toReal := by
  have hi := hg.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hg.aestronglyMeasurable] at hi ⊢
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := ν₀)] with x hx
  have hh := ENNReal.toReal_mono hi.ne hx
  rwa [toReal_eNorm,Real.norm_eq_abs] at hh

-- claim: E6-t7-1@1
/-- Theorem 7.1, arXiv:1104.0306v1, p. 19. Existence, uniqueness,
the trace bound with constant one, and (7.2) for all bounded data.
The coefficient is the normalization (3.4). The nonlinear boundary
value is the signed inverse power of the continuous trace. -/
theorem elliptic (μ : Measure E) [μ.IsAddHaarMeasure]
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) :
    (∀ g : E → ℝ, MemLp g ∞ (μ.restrict Ω) →
      ∃! U : chamber μ Ω hσ, Weak hb m (mu σ) g U) ∧
    (∀ (g : E → ℝ) (U : chamber μ Ω hσ), MemLp g ∞ (μ.restrict Ω) →
      Weak hb m (mu σ) g U →
      eLpNorm (⇑(tr μ hb hσ U)) ∞ (μ.restrict Ω) ≤
        ENNReal.ofReal ((eLpNorm g ∞ (μ.restrict Ω)).toReal^m)) ∧
    (∀ (f g : E → ℝ) (U V : chamber μ Ω hσ),
      Weak hb m (mu σ) f U → Weak hb m (mu σ) g V →
      gap (μ.restrict Ω) (response (tr μ hb hσ) m U) (response (tr μ hb hσ) m V) ≤
        gap (μ.restrict Ω) f g) := by
  let _ : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hh := mu_pos hσ
  refine ⟨?_,?_,fun _ _ _ _ hu hv => hu.contract hv ho hm hh⟩
  · intro g hg
    obtain ⟨U,hu⟩ := exists_weak ho hb hσ hm hh (hg.integrable le_top) (essential hg)
    exact ⟨U,hu,fun _ hv => hv.unique hu ho hm hh⟩
  intro g U hg hu
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hu.trace_bound ho hm hh ENNReal.toReal_nonneg (essential hg)] with x hx
  rw [Real.norm_eq_abs]
  exact hx

#print axioms weighted
#print axioms elliptic

end NonLocalLib.Application.E6Cylinder
