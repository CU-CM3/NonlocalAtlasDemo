module

public import NonLocalLib.Application.G8MinimumErrors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration of the error bound with two independent scales
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

variable [Fintype ι] [μ.IsAddHaarMeasure] {M : ℝ}

theorem masked_integral (B : Profile E) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : LabelData μ Ω γ p a b s) (H : Weighted μ Ω γ u G)
    (hg : AEStronglyMeasurable γ (μ.restrict Ω))
    (hr : 0 < r) (hr' : 2*r ≤ s) (hr₁ : r ≤ 1) (hm : Bounds B γ p Ω a b r M)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    IntegrableOn (jetError γ u G (B.mask r p * f)) Ω μ ∧
    (∫ x in Ω, jetError γ u G (B.mask r p * f) x ∂μ) ≤
      leftCost B a b * (∫ x in Ω, windows p a r γ u G x ∂μ) +
        8*M * (∫ x in Ω, jetError (fun _ => 1) u G f x ∂μ) := by
  let D := jetError γ u G (B.mask r p * f)
  let A := fun x => leftCost B a b * windows p a r γ u G x +
    8*M * jetError (fun _ => 1) u G f x
  have h₁ := (window_int (a := a) (r := r) (p := p) H).const_mul (leftCost B a b)
  have h₂ := (ordinary_error ho hb H.toH1 hf).const_mul (8*M)
  have ha : IntegrableOn A Ω μ := h₁.add h₂
  have hle : D ≤ᵐ[μ.restrict Ω] A := by
    filter_upwards [ae_restrict_mem ho.measurableSet,H.nonneg,h.formula] with x hx hγ he
    exact masked_bound B h hr hr' hr₁ hm hx hγ he hf
  have hd : IntegrableOn D Ω μ := by
    apply Integrable.mono' ha
    · obtain ⟨hv,hq⟩ := control_smooth (μ := μ) ho hb ((B.regular r p).mul hf)
      exact (H.value.sub hv).integrable_sq.aestronglyMeasurable.add
        (hg.mul (H.grad.sub hq).norm.integrable_sq.aestronglyMeasurable)
    filter_upwards [hle,H.nonneg] with x hx hγ
    rwa [Real.norm_of_nonneg (show 0 ≤ D x by unfold D jetError; positivity)]
  refine ⟨hd,(integral_mono_ae hd ha hle).trans ?_⟩
  unfold A
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]

end NonLocalLib.Application.G8.Balls.Variational
