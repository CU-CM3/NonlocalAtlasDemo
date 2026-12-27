module

public import NonLocalLib.Application.E6CylinderElliptic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density of the cylinder trace in the space of square-integrable data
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

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem realize (φ : E → ℝ) (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) : ∃ a : tests Ω, foot a.val = φ := by
  let ψ : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let w := fun z : Space E => φ (P z).1 * ψ (P z).2
  have h : tsupport w ⊆ P ⁻¹' (tsupport φ ×ˢ tsupport (⇑ψ)) := by
    apply closure_minimal _ (((isClosed_tsupport _).prod (isClosed_tsupport _)).preimage P.continuous)
    intro z hz
    exact ⟨subset_tsupport φ (left_ne_zero_of_mul hz),subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hw : Core Ω w := by
    refine ⟨(hd.comp P.contDiff.fst).mul (ψ.contDiff.comp P.contDiff.snd),?_,
      fun z hz => hs (h hz).1⟩
    refine ((hk.isCompact.prod ψ.hasCompactSupport.isCompact).image P.symm.continuous).of_isClosed_subset
      (isClosed_tsupport _) ?_
    exact fun z hz => ⟨P z,h hz,P.symm_apply_apply z⟩
  refine ⟨⟨w,hw⟩,?_⟩
  funext x
  change φ x * ψ 0 = φ x
  rw [ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le),mul_one]

theorem dense_trace (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hσ : σ ∈ Ioo (0:ℝ) 2) :
    DenseRange (tr μ hb hσ) := by
  let _ : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let L := (tr μ hb hσ).toLinearMap
  have h : (LinearMap.range L).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff,eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    have hi := (Lp.memLp f).integrable (by norm_num)
    have hz : ∀ᵐ x ∂μ.restrict Ω, f x = 0 := by
      rw [ae_restrict_iff' ho.measurableSet]
      apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (IntegrableOn.locallyIntegrableOn hi)
      intro φ hd hk hs
      obtain ⟨a,ha⟩ := realize φ hd hk hs
      have he := hf _ ⟨embed μ Ω hσ a,rfl⟩
      rw [L2.inner_def] at he
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),zero_smul])]
      refine (integral_congr_ae ?_).trans he
      filter_upwards [tr_test_ae (μ := μ) ho hb hσ a] with x hx
      change _ = ⟪tr μ hb hσ (embed μ Ω hσ a) x,f x⟫
      rw [hx,ha,Real.inner_apply,smul_eq_mul,mul_comm]
    have he : ⇑f =ᵐ[μ.restrict Ω] (0 : E → ℝ) := hz
    exact (show f = 0 from Lp.ext (he.trans (Lp.coeFn_zero _ _ _).symm))
  intro f
  change f ∈ (LinearMap.range L).topologicalClosure
  rw [h]
  trivial

end NonLocalLib.Application.E6Cylinder
