module

public import NonLocalLib.Application.E4ForceRestore
public import NonLocalLib.Application.E4ForceHalf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Hölder decay without a seminorm on the right
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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

open Gain

theorem flat_unit (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 2 ≤ p)
    (hs : s ∈ Ioo (0:ℝ) 1) (hγ : γ ∈ Ioo (0:ℝ) (min (s*p/(p-1)) 1)) :
    ∃ C > (0:ℝ), ∀ u, Patch μ p (s*p) u 1 1 →
      ∀ τ : ℝ, 0 < τ → τ ≤ 1/4 → Flat μ u 0 τ (C*τ^γ) := by
  obtain ⟨L,hL,hl⟩ := unit_bound μ hp hs.1 hs.2 hγ.1 hγ.2
  have hH := zero_lt_one.trans_le (uniform_bounds μ p s).1
  refine ⟨L*2^γ*uniform μ p s,by positivity,?_⟩
  intro u hu τ ht ht'
  have hR : (0:ℝ)<1/2 := by norm_num
  let v := zoom u 0 hR (uniform μ p s)
  obtain ⟨he,hh⟩ := hl v (normal_half (by linarith) hs.1 hs.2 hu)
  have h : Flat μ v 0 (2*τ) (L*(2*τ)^γ) := by
    refine ⟨precise μ v 0,?_⟩
    have hi : ball (0:E) (2*τ) ⊆ ball 0 1 := ball_subset_ball (by linarith)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hi he,
      ae_restrict_mem measurableSet_ball] with x hx hx'
    rw [← hx]
    have h' := ball_subset_ball (show 2*τ ≤ 1/2 by linarith) hx'
    exact (hh x h' 0 (mem_ball_self hR)).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg (mem_ball.mp hx').le hγ.1.le) hL.le)
  have h' := restore hR hH (o:=0) (u:=u) h
  rw [show (1:ℝ)/2*(2*τ) = τ by ring,mul_rpow two_pos.le ht.le] at h'
  exact h'.enlarge (le_of_eq (by ring))

def Decay (μ : Measure E) (p σ γ C : ℝ) :=
  ∀ (u : E → ℝ) (o : E) (R H : ℝ), 0 < R → 0 < H →
    Space (μ.restrict (ball o R)) p (dim E+σ) u →
    Remote μ p (dim E+σ) u → TestedOn μ p (dim E+σ) u (ball o R) →
    (∀ᵐ y ∂μ.restrict (ball o R), |u y| ≤ H) → R^σ * outside μ p σ u o R ≤ H^(p-1) →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1/4 → Flat μ u o (R*τ) (C*τ^γ*H)

theorem decay (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 2 ≤ p)
    (hs : s ∈ Ioo (0:ℝ) 1) (hγ : γ ∈ Ioo (0:ℝ) (min (s*p/(p-1)) 1)) :
    ∃ C > (0:ℝ), Decay μ p (s*p) γ C := by
  obtain ⟨C,hc,h⟩ := flat_unit μ hp hs hγ
  refine ⟨C,hc,?_⟩
  intro u o R H hR hH hu hr hw hx ht τ hτ hτ'
  apply restore hR hH
  apply h _ _ τ hτ hτ'
  refine ⟨zoom_space hu hR hH (chart_map μ o hR),zoom_cap hR hH hx,
    zoom_remote hr o hR hH,?_,zoom_tested hw hR hH⟩
  rw [zoom_tail μ p (s*p) u o hR hH,div_le_one (by positivity)]
  exact ht

#print axioms decay

end NonLocalLib.Application.E4.Force
