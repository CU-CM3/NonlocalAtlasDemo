module

public import NonLocalLib.Application.E6ChamberFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower semicontinuity of finite power moments in L¹
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
variable {b : ℝ} {a : tests Ω}
local notation "𝕌" => (volume : Measure E)
open SignTest

variable {U : chamber (volume : Measure E) Ω hσ}

open E6Mild E6MildTests E5Tests OrderGap
open E6Continue.Clock (mu mu_pos)
variable {X Y : Lp ℝ 1 (volume : Measure E)} {G : Energy (bond E σ)}

open E6StepIteration E6StepRows E6EulerGrid E6EulerContinuity
variable {J : Resolver (volume.restrict Ω)} {K : Resolver (volume : Measure E)}
  {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
  {T : ℝ≥0 → bounded (volume.restrict Ω) → bounded (volume.restrict Ω)}
  {p : ℝ} {t s : ℝ≥0}

variable {R : Flow (bounded (volume.restrict Ω))} {x y : Lp ℝ 1 (volume.restrict Ω)}

variable {M : Type*} [MeasurableSpace M] {ν : Measure M}

/-- Both integrability and the estimate are retained in the limit. -/
theorem retain {F : ℕ → Lp ℝ 1 ν} {G : Lp ℝ 1 ν}
    (hf : Tendsto F atTop (𝓝 G)) (hp : 1 ≤ p)
    (hi : ∀ n, Integrable (fun x => |F n x|^p) ν)
    (hb : ∀ n, mass ν p (F n) ≤ B) :
    Integrable (fun x => |G x|^p) ν ∧ mass ν p G ≤ B := by
  have h₀ : 0 ≤ B := le_trans (integral_nonneg (fun _ => rpow_nonneg (abs_nonneg _) _)) (hb 0)
  obtain ⟨s,_,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  let H := fun n x => ENNReal.ofReal (|F (s n) x|^p)
  have hm (n) : AEMeasurable (H n) ν :=
    (hi _).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hL : (∫⁻ x, ENNReal.ofReal (|G x|^p) ∂ν) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hm).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [ht] with x hx
      have hv := (ENNReal.continuous_ofReal.tendsto _).comp
        (hx.abs.rpow_const (Or.inr (zero_le_one.trans hp)))
      exact hv.liminf_eq.symm.le
    refine liminf_le_of_le (h := ?_)
    intro b h
    obtain ⟨n,hn⟩ := h.exists
    refine hn.trans ?_
    unfold H
    rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (Eventually.of_forall fun _ =>
      rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (hb _)
  have hn : (0 : M → ℝ) ≤ᵐ[ν] (fun x => |G x|^p) :=
    Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _
  have hs : Integrable (fun x => |G x|^p) ν :=
    ⟨(show Measurable (fun x => |G x|^p) by
        have hm := (Lp.stronglyMeasurable G).measurable
        fun_prop).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hs,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hs hn] at hL
  exact (ENNReal.ofReal_le_ofReal_iff h₀).mp hL

end NonLocalLib.Application.E6Cylinder.Trajectories
