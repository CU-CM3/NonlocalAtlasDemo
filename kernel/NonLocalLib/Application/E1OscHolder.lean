module

public import NonLocalLib.Application.E1OscNearby
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Essential ranges give the pointwise Hölder seminorm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

def slope (θ β g : ℝ) := 2*θ^(-β)*(2/g)^β

def HolderOn (u : E → ℝ) (B : Set E) (β K : ℝ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, |u x-u y| ≤ K*dist x y ^ β

def Interior (Ω : Set E) (u : E → ℝ) (β : ℝ) :=
  ∀ x ∈ Ω, ∃ r > (0:ℝ), ∃ K > (0:ℝ), HolderOn u (ball x r) β K

theorem slope_pos (hθ : 0 < θ) (hg : 0 < g) (β : ℝ) : 0 < slope θ β g := by
  unfold slope;positivity

theorem Step.holder (hc : Step μ p σ L θ α b M)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p) (hθ : 0 < θ) (hθ' : θ < 1)
    (hβ : 0 < β) (hβ' : β ≤ α) (hγ : β*(p-1) ≤ σ-dim E*b)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hin : ball o R ⊆ Ω)
    (hg : 0 < g) (hH : 0 < H)
    (hB : ∀ x ∈ ball o (R-g), Band μ p σ u x g H)
    (hf : Source (μ.restrict (ball o R)) b F f) (hF : M*g^(σ-dim E*b)*F ≤ H^(p-1)) :
    HolderOn (precise μ u) (ball o (R-g)) β (slope θ β g*H) := by
  intro x hx y hy
  by_cases he : x = y
  · subst y
    rw [sub_self,abs_zero,dist_self,zero_rpow hβ.ne',mul_zero]
  have hd := dist_pos.mpr he
  have h₀ : 0 < 2*dist x y := by positivity
  have heq : slope θ β g*H*dist x y ^ β = 2*(θ^(-β)*(2*dist x y/g)^β*H) := by
    rw [slope,show 2*dist x y/g = 2/g*dist x y by ring,mul_rpow (by positivity) hd.le]
    ring
  rw [heq]
  rcases le_total (2*dist x y) g with h|h
  · have hi : ball x g ⊆ ball o R := ball_subset_closedBall.trans (enclosed hx)
    have hy' : y ∈ ball x (2*dist x y) := mem_ball.mpr (by rw [dist_comm];linarith)
    exact hc.oscillation hp hs hs' hθ hθ' hβ' hγ hu (hi.trans hin) hg hH
      (hB x hx) (hf.shrink hi measurableSet_ball) hF hβ h₀ h (mem_ball_self h₀) hy'
  have ha (z : E) (hz : z ∈ ball o (R-g)) : |precise μ u z| ≤ H := by
    have hz' : ∀ᵐ a ∂μ.restrict (ball z g), |u a-0| ≤ H := by simpa using (hB z hz).near
    simpa using point_value hz' (mem_ball_self hg)
  have h₁ : 1 ≤ θ^(-β) := by
    simpa using rpow_le_rpow_of_exponent_ge hθ hθ'.le (neg_nonpos.mpr hβ.le)
  have h₂ := one_le_rpow ((one_le_div hg).mpr h) hβ.le
  have h₃ := le_mul_of_one_le_left hH.le (one_le_mul_of_one_le_of_one_le h₁ h₂)
  exact (abs_sub _ _).trans ((add_le_add (ha x hx) (ha y hy)).trans (by linarith only [h₃]))

#print axioms Step.holder

end NonLocalLib.Application.E1.Osc
