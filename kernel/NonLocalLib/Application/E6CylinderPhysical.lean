module

public import NonLocalLib.Application.E6CylinderGround
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cylinder weak formulation for every compactly supported C¹ test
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

variable {hσ : σ ∈ Ioo (0:ℝ) 2} {K : Set (Space E)}

variable {Φ : ℝ × Space E → ℝ}

open E6Continue.Clock (mu mu_pos)
open NonLocalLib.Kernel ContractiveExtension

def sourceAction (u : ℝ≥0 → bounded (μ.restrict Ω))
    (Φ : ℝ × Space E → ℝ) (t : ℝ) :=
  ∫ x in Ω, (u t.toNNReal).val x * velocity Φ t x ∂μ

def spaceAction (W : Curve (chamber μ Ω hσ)) (Φ : ℝ × Space E → ℝ) (t : ℝ) :=
  ∫ z in {z : E × ℝ | z.1 ∈ Ω}, ⟪(W t).val z,field σ (slice Φ t) z⟫ ∂μ.prod vertical

/-- Definition 4.2, p. 13. Each interior field is represented in weighted
gradient coordinates, so the two square-root factors give y^(1-σ). -/
def Physical (u : ℝ≥0 → bounded (μ.restrict Ω)) (W : Curve (chamber μ Ω hσ)) : Prop :=
  ∀ Φ, Test Ω Φ →
    IntegrableOn (sourceAction u Φ) (Ioi 0) volume ∧
    IntegrableOn (spaceAction W Φ) (Ioi 0) volume ∧
    (∫ t in Ioi (0:ℝ), sourceAction u Φ t) =
      mu σ * ∫ t in Ioi (0:ℝ), spaceAction W Φ t

theorem Test.action (h : Test Ω Φ) (W : Curve (chamber μ Ω hσ))
    {P : ℝ → chamber μ Ω hσ}
    (he : ∀ t, ⇑(P t).val =ᵐ[μ.prod vertical] field σ (slice Φ t)) (t : ℝ) :
    spaceAction W Φ t = ⟪W t,P t⟫ := by
  unfold spaceAction
  rw [Submodule.coe_inner,L2.inner_def]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards [he t] with z hz
    rw [hz]
  intro z hz
  have hx : WithLp.toLp 2 z ∉ tsupport (slice Φ t) :=
    fun hh => hz ((h.regular t).lateral _ hh)
  rw [outside (u := slice Φ t) (subset_refl _) hx,inner_zero_right]

variable [Nontrivial E] [IsFiniteMeasure (μ.restrict Ω)]

theorem physical (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u : ℝ≥0 → bounded (μ.restrict Ω)) (W : Curve (chamber μ Ω hσ))
    (hu : Continuous fun t : ℝ => data (u t.toNNReal))
    (eq : Equation (tr μ hb hσ) (mu σ) u W) :
    Physical u W := by
  intro Φ h
  obtain ⟨P,hc,hk,hP,hT,hz⟩ := h.path ho hb μ hσ
  obtain ⟨q,hq,hq',hd⟩ := h.differentiate hT
  have h₁ : sourceAction u Φ = fun t : ℝ => ⟪data (u t.toNNReal),q t⟫ := by
    funext t
    rw [sourceAction,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [data_ae (u t.toNNReal),hq' t] with x hx hy
    rw [Real.inner_apply,hx,hy]
  have h₂ : spaceAction W Φ = fun t => ⟪W t,P t⟫ := funext (h.action W hP)
  have hP' : MemLp P 2 volume := hc.memLp_of_hasCompactSupport hk
  have hp : HasCompactSupport (fun t => tr μ hb hσ (P t)) := hk.comp_left (map_zero _)
  have hq'' : HasCompactSupport q := (show q = deriv (fun t => tr μ hb hσ (P t))
      from funext fun t => (hd t).deriv.symm) ▸ hp.deriv
  have hi : Integrable (sourceAction u Φ) := by
    rw [h₁]
    apply (hu.inner hq).integrable_of_hasCompactSupport
    apply hq''.isCompact.of_isClosed_subset (isClosed_tsupport _)
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro t ht
    exact subset_tsupport _ fun e => ht (by simp [e])
  have hj : Integrable (spaceAction W Φ) := by
    rw [h₂]
    exact inner_int (Lp.memLp W) hP'
  refine ⟨hi.integrableOn,hj.integrableOn,?_⟩
  have hl (t : ℝ) (ht : t ∉ Ioi (0:ℝ)) : sourceAction u Φ t = 0 := by
    simp [sourceAction,h.no_past (le_of_not_gt ht)]
  have hr (t : ℝ) (ht : t ∉ Ioi (0:ℝ)) : spaceAction W Φ t = 0 := by
    have hn : t ∉ Prod.fst '' tsupport Φ := by
      rintro ⟨z,hz',rfl⟩
      exact ht (h.positive z hz')
    rw [h₂]
    simp [hz t hn]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hr,h₁,h₂]
  exact eq P _ q hP' (fun _ => rfl) hp hd hq

end NonLocalLib.Application.E6Cylinder
