module

public import NonLocalLib.Application.N16GainGlue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Gain on the entire zero extension in both exponent ranges
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

variable {h g : C9.Space n → ℝ}
local notation "μ₂" => Measure.prod (volume : Measure (C9.Space n)) (volume : Measure (C9.Space n))

variable {κ : C9.Space n → ℂ}

variable {u w f φ ψ : C9.Space n → ℝ}
open E6Continue.Spectral

variable {K S T : Set (C9.Space n)}

theorem SpectralWeak.gain (hs : 0 < s) (hl : s < 1)
    (ha : 0 < σ) (hb : σ < 1/2) (hc : 0 < c) (hf : Reg (σ-s) F)
    (hu : SpectralWeak (closure Ω) s c F u) (hΩ : Bornology.IsBounded Ω)
    (hd : SmoothBoundary Ω) : H (s+σ) u := by
  apply Covered.result _ hu.supp
  refine hΩ.isCompact_closure.induction_on (covered_empty _ _)
    (fun _ _ h ht => ht.mono h) (fun _ _ h₁ h₂ => h₁.union h₂) ?_
  intro x hx
  obtain ⟨R,hR,h⟩ := hd.patch hx
  let b : ContDiffBump x := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  refine ⟨ball x (R/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hR)),
    b,b.contDiff,fun _ hy => b.one_of_mem_closedBall (ball_subset_closedBall hy),?_⟩
  intro f hdiff
  have h₁ : ContDiff ℝ ∞ ((b : X → ℝ)*f) := b.contDiff.mul hdiff
  have h₂ : HasCompactSupport ((b : X → ℝ)*f) := b.hasCompactSupport.mul_right
  refine ⟨hu.basic.mul h₁.continuous h₂, on_patch hs hl ha hb hc hf hu h₁ h₂ ?_ h⟩
  exact (Function.support_mul_subset_left _ _).trans b.support_eq.subset

theorem SpectralWeak.range (hs : 0 < s) (hl : s < 1) (hc : 0 < c)
    (hf : Reg r F) (hu : SpectralWeak (closure Ω) s c F u) (hΩ : Bornology.IsBounded Ω)
    (hd : SmoothBoundary Ω) (ha : σ ≤ s+r) (hb : σ < 1/2) : H (s+σ) u := by
  rcases le_or_gt σ 0 with h|h
  · exact Reg.lower hu.space (by linarith)
  exact gain hs hl h hb hc (hf.lower (by linarith)) hu hΩ hd

theorem SpectralWeak.regularity (hs : 0 < s) (hl : s < 1) (hc : 0 < c)
    (hf : Reg r F) (hu : SpectralWeak (closure Ω) s c F u)
    (hΩ : Bornology.IsBounded Ω) (hd : SmoothBoundary Ω) :
    (s+r < 1/2 → H (2*s+r) u) ∧
    (1/2 ≤ s+r → ∀ ε : ℝ, 0 < ε → H (s+1/2-ε) u) := by
  constructor
  · intro h
    rw [show 2*s+r = s+(s+r) by ring]
    exact hu.range hs hl hc hf hΩ hd le_rfl h
  intro h ε hε
  rw [add_sub_assoc]
  exact hu.range hs hl hc hf hΩ hd (by linarith) (by linarith)

#print axioms SpectralWeak.regularity

end NonLocalLib.Application.N16.Gain
