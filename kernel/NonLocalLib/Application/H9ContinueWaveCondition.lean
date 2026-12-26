module

public import NonLocalLib.Application.H9ContinueWave
public import NonLocalLib.Application.H9ContinueCondition
public import NonLocalLib.Application.H9ContinueOuter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H9 · The diffusion-wave formula under Condition 3.1

We derive the inverse condition used by the contour argument from
either branch of the paper's stability condition. Only existence of
the resolvent in (3) is used, not its norm estimate. No regularity
of the data beyond that needed to form the finite samples is needed
for the representation formula.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k : ℕ} {α β ρ τ δ R θ s : ℝ} {z u : ℂ} {cfl : Prop}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {M : Submodule ℂ (H × H)}

/-- Either α is strictly below the stability threshold or the
Galerkin operator satisfies the CFL criterion with strict margin. -/
def condition (k : ℕ) (τ α : ℝ) (M : Submodule ℂ (H × H)) : Prop :=
  angleTest k α ∨ ∃ A : H →L[ℂ] H, represents M A ∧ A.toLinearMap.IsSymmetric ∧
    stepTest k α (τ^α * numericalRadius A)

def cutoffRadius (τ θ : ℝ) := Real.pi / (τ * Real.sin θ)

theorem cutoff_sector (ht : 0 < τ) (hd : 0 < δ) (hd' : τ*δ ≤ Real.pi)
    (h : Real.pi/2 < θ) (h' : θ < Real.pi) : Sector τ δ (cutoffRadius τ θ) θ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (Real.pi_div_two_pos.trans h) h'
  have hr : 0 < cutoffRadius τ θ := div_pos Real.pi_pos (mul_pos ht hs)
  have he : τ * (cutoffRadius τ θ * Real.sin θ) = Real.pi := by
    unfold cutoffRadius
    field_simp
  have he' : δ ≤ cutoffRadius τ θ * Real.sin θ := (mul_le_mul_iff_right₀ ht).mp (hd'.trans_eq he.symm)
  exact ⟨ht,hd,h,h',he'.trans (mul_le_of_le_one_right hr.le (Real.sin_le_one _)),he',he⟩

theorem cutoff_near (ht : 0 < τ) (hd : 0 < δ) (hd' : τ*δ ≤ Real.pi) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2), Sector τ δ (cutoffRadius τ θ) θ := by
  have hup : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hup)]
    with θ h h'
  exact cutoff_sector ht hd hd' h h'

variable [CompleteSpace H]

theorem condition.admissible (hc : condition k τ α M) (hk : 1 ≤ k) (hk' : k ≤ 6)
    (ha : 0 < α) (ha' : α < 2) (hQ : ∀ w ∈ slitPlane, hasInverse M w) :
    ∀ᶠ θ in 𝓝 (Real.pi/2), ∀ δ R, Sector τ δ R θ →
      Admissible k τ α δ R θ M (inverseAt M) := by
  rcases hc with h|⟨A,hA,hs,h⟩
  · have hb := stable_sheet hk hk' ha ha' (h.boundary (β := τ^α*0) hk hk' ha)
    filter_upwards [hb] with θ ht
    intro δ R g
    obtain ⟨hthin,hf⟩ := ht _ _ _ g
    exact ⟨g,hk,hk',hthin,fun z hz =>
      ((hf z hz).resolvent g.step hQ (fun e => e.elim)).spec⟩
  · have hb := stable_sheet hk hk' ha ha' h.boundary
    filter_upwards [hb] with θ ht
    intro δ R g
    obtain ⟨hthin,hf⟩ := ht _ _ _ g
    exact ⟨g,hk,hk',hthin,fun z hz =>
      ((hf z hz).resolvent g.step hQ (fun _ _ => symmetric_exterior hA hs)).spec⟩

variable [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
  {n N : ℕ} {v Av u Au : H} {U AU g D : ℕ → H}
  {a c : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

/-- The four contour terms of (29) under Condition 3.1. For
every sufficiently small radius δ, the formula holds for all
angles sufficiently close to π/2 from above. The primitive samples
are g, D i is f^(i)(0), and u is the initial velocity. The residual
transform uses the zero extension past the last gridpoint N. -/
theorem wave_condition (ht : 0 < τ) (hd : 0 < δ) (hd' : τ*δ ≤ Real.pi)
    (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 1 < α) (ha' : α < 2)
    (hc : condition k τ α M) (hQ : ∀ w ∈ slitPlane, hasInverse M w)
    (hv : graph M v Av) (hu : graph M u Au) (hU : ∀ j ≤ n, graph M (U j) (AU j))
    (h₀ : U 0 = v) (ha₀ : AU 0 = Av) (hg : g 0 = 0) (hn : n ≤ N)
    (step : ∀ j, 0 < j → j ≤ n →
      WaveStep k τ α (k-2) v Av u Au D g U AU a c b j) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2),
      waveIncrement τ v u U n =
        integralTerm k τ α δ (cutoffRadius τ θ) θ (inverseAt M) n (constantTransform k a Av) +
        integralTerm k τ α δ (cutoffRadius τ θ) θ (inverseAt M) n (velocityTransform τ k c Au) +
        integralTerm k τ α δ (cutoffRadius τ θ) θ (inverseAt M) n (fun z =>
          symbol k τ z • taylorTransform τ (k-2) D z + startTransform τ k (k-2) 0 b D z) +
        integralTerm k τ α δ (cutoffRadius τ θ) θ (inverseAt M) n (fun z =>
          symbol k τ z • prefixSum (waveRemainder τ (k-2) D g) N z) := by
  have h := hc.admissible hk hk' (zero_lt_one.trans ha) ha' hQ
  filter_upwards [cutoff_near ht hd hd',h.filter_mono nhdsWithin_le_nhds] with θ g h
  exact wave (h _ _ g) hv hu hU h₀ ha₀ hg hn step

#print axioms wave_condition

end NonLocalLib.Application.H9Continue
