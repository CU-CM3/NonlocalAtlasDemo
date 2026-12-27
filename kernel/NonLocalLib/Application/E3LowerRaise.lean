module

public import NonLocalLib.Application.E3LowerRow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Higher local integrability from the first weighted test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def extra (μ : Measure E) (p σ L A β D : ℝ) :=
  unitVol μ*threshold (dim E) β D +
    slopeCost (dim E) (unitVol μ) p σ β D * allowance μ p σ L β A

theorem raise_moment (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p) (hσ : σ < dim E)
    (h : Normal μ Ω p σ L K₀ f u o R)
    (hm : Lift μ u o R R (p-1) A) (hA : 0 < A)
    (he : D = spread (unitVol μ) p A) (hb : β = power (dim E) p σ) :
    Lift μ u o R (R/2) ((1+β)*(p-1)) (extra μ p σ L A β D) := by
  obtain ⟨hb₀,hb₁⟩ : 0 < β ∧ β ≤ 1 := hb.symm ▸ power_range dim_pos hp hs hσ
  have hD : 0 < D := he.symm ▸ spread_pos (unit_pos μ) p hA
  have hR := h.radius
  let φ := hat o R (R/8)
  have hφ : Ramp o R (R/8) φ := ramp _ _ (by positivity)
  have hd : Dual β 0 0 := Or.inl ⟨rfl,rfl⟩
  obtain ⟨hg,_,hg'⟩ := tally hp hs hs' hb₀ hb₁ hd le_rfl hφ h (A:=A) (by simpa using hm)
  let G := fun z => |work p β 0 K₀ u φ z|
  let J := fun x => ∫ y, G (x,y) ∂μ
  let B := ball o (R/2)
  let C := slopeCost (dim E) (unitVol μ) p σ β D
  let X := threshold (dim E) β D
  have hC : 0 < C := slopeCost_pos _ _ _ (unit_pos μ) hb₀ hD
  have hx : 0 < X := threshold_pos _ _ hD
  let _ := finite_ball μ o (R/2)
  have hj : Integrable J μ := hg.abs.integral_prod_left
  have h₁ : Integrable (fun _ : E => X) (μ.restrict B) := integrable_const _
  have h₂ := hj.restrict (s:=B) |>.const_mul (C*R^σ)
  have h₃ := h₁.add h₂
  have h₄ : ∀ᵐ x ∂μ.restrict B, level (u x)^((1+β)*(p-1)) ≤ X+C*R^σ*J x := by
    have hi : B ⊆ ball o R := ball_subset_ball (by linarith)
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_mono (Measure.restrict_mono hi le_rfl)
      h.sign,ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h.sol.elliptic),
      ae_restrict_of_ae hg.abs.prod_right_ae] with x hx₁ hx₂ hk hj'
    exact row_bound hp hs hσ hR hx₁ hφ hx₂ h.sign (hk.mono fun _ hy => hy.1) hm hA he hb hj'
  have h₅ : Integrable (fun x => level (u x)^((1+β)*(p-1))) (μ.restrict B) :=
    h₃.mono_nonneg (by
      have hu := h.sol.measurable
      apply Measurable.aestronglyMeasurable
      unfold level
      fun_prop) (Eventually.of_forall fun _ => rpow_nonneg (level_pos _).le _) h₄
  refine ⟨h₅,(integral_mono_ae h₅ h₃ h₄).trans ?_⟩
  rw [Pi.add_def,integral_add h₁ h₂,setIntegral_const,smul_eq_mul,integral_const_mul]
  have h₆ : μ.real B ≤ unitVol μ*R^(dim E) := by
    rw [← volume_formula μ o hR]
    exact measureReal_mono (ball_subset_ball (by linarith)) measure_ball_lt_top.ne
  have h₇ : R^σ*(∫ x in B, J x ∂μ) ≤ R^(dim E)*allowance μ p σ L β A := by
    refine (mul_le_mul_of_nonneg_left (setIntegral_le_integral hj
      (Eventually.of_forall fun x => integral_nonneg fun _ => abs_nonneg _))
        (rpow_nonneg hR.le _)).trans ?_
    unfold J
    rw [← integral_prod G hg.abs]
    exact hg'
  refine (add_le_add (mul_le_mul_of_nonneg_right h₆ hx.le) (show C*R^σ*(∫ x in B, J x ∂μ) ≤ _
    from (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h₇ hC.le))).trans_eq ?_
  unfold extra C X
  ring

#print axioms raise_moment

end NonLocalLib.Application.E3.Lower
