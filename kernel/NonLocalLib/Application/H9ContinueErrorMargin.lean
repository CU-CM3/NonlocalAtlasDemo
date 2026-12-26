module

public import NonLocalLib.Application.H9ContinueErrorWaveOrder
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H9 · The two stability regimes of Condition 3.1
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

open MeasureTheory

variable {D : ℝ → E} {T ξ q : ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Submodule ℂ (H × H)} {u₀ c : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

/-- A fixed upper bound for the scaled numerical radius is used
throughout a CFL family. In the first branch every step is allowed. -/
def allowed (L : Submodule ℂ (H × H)) (k : ℕ) (α a τ : ℝ) : Prop :=
  angleTest k α ∨ ∃ A : H →L[ℂ] H, represents L A ∧ A.toLinearMap.IsSymmetric ∧
    τ^α * numericalRadius A ≤ a

def margin (k : ℕ) (α a : ℝ) : Prop := angleTest k α ∨ (0 ≤ a ∧ stepTest k α a)

theorem condition.family (hτ : 0 < τ) (hc : condition k τ α L) :
    ∃ a : ℝ, margin k α a ∧ allowed L k α a τ := by
  rcases hc with h|⟨A,hA,hS,h⟩
  · exact ⟨0,.inl h,.inl h⟩
  have hp : 0 ≤ numericalRadius A := by
    rw [numericalRadius,← A.norm_eq_iSup_rayleighQuotient hS]
    exact norm_nonneg _
  exact ⟨_,.inr ⟨mul_nonneg (Real.rpow_nonneg hτ.le _) hp,h⟩,.inr ⟨A,hA,hS,le_rfl⟩⟩

theorem margin.condition (h : margin k α a) (ha : allowed L k α a τ) : condition k τ α L := by
  rcases h with h|⟨_,γ,hγ,h⟩
  · exact .inl h
  rcases ha with ha|⟨A,hA,hS,hb⟩
  · exact .inl ha
  exact .inr ⟨A,hA,hS,γ,hγ,fun z hz hn hs =>
    (add_le_add_left hb γ).trans (h z hz hn hs)⟩

variable [CompleteSpace H]

theorem wave_order (hk : 2 ≤ k) (hk' : k ≤ 6) (ha : 1 < α) (ha' : α < 2)
    (hm : sectorial L) (hc : margin k α a)
    (h₃₀ : atOne k (fun z => mu k u₀ z - 1)) (h₃₁ : criterion k 2 (velocityMoment k c))
    (h₃₂ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k j (waveMoment k j (b j))) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2), waveOrder L k α θ u₀ c b (allowed L k α a) := by
  have ho : 1 ≤ k := by omega
  by_cases hung : angleTest k α
  · filter_upwards [stable_angle ho hk' ha ha' hung] with θ h
    exact (wave_uniform h hm le_rfl zero_lt_one hk ha' h₃₀ h₃₁ h₃₂).mono
      (fun _ _ => False.elim)
  obtain ⟨hp,hs⟩ := hc.resolve_left hung
  obtain ⟨β,hβ,hh⟩ := stable_cfl ho hk' ha ha' hs
  filter_upwards [hh] with θ h
  apply (wave_uniform h hm hp hβ hk ha' h₃₀ h₃₁ h₃₂).mono
  intro τ ht
  obtain ⟨A,hA,hS,hg⟩ := ht.resolve_left hung
  exact Galerkin_step hA hS hg

#print axioms condition.family
#print axioms wave_order

end NonLocalLib.Application.H9Continue
