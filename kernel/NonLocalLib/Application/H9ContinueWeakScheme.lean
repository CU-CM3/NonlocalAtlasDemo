module

public import NonLocalLib.Application.H9ContinueWeakSub
public import NonLocalLib.Application.H9ContinueWeakWave
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The corrected diffusion-wave estimate for weak derivatives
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

variable {u₀ c : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Submodule ℂ (H × H)}

theorem weak_wave_order (hk : 2 ≤ k) (hk' : k ≤ 6) (ha : 1 < α) (ha' : α < 2)
    (hm : sectorial L) (hc : margin k α a)
    (h₃₀ : atOne k (fun z => mu k u₀ z - 1)) (h₃₁ : criterion k 2 (velocityMoment k c))
    (h₃₂ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k j (waveMoment k j (b j))) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2), weakWaveOrder L k α θ u₀ c b (allowed L k α a) := by
  have ho : 1 ≤ k := by omega
  by_cases hung : angleTest k α
  · filter_upwards [stable_angle ho hk' ha ha' hung] with θ h
    exact (weak_wave_uniform h hm le_rfl zero_lt_one hk ha' h₃₀ h₃₁ h₃₂).mono
      (fun _ _ => False.elim)
  obtain ⟨hp,hs⟩ := hc.resolve_left hung
  obtain ⟨β,hβ,hh⟩ := stable_cfl ho hk' ha ha' hs
  filter_upwards [hh] with θ h
  apply (weak_wave_uniform h hm hp hβ hk ha' h₃₀ h₃₁ h₃₂).mono
  intro τ ht
  obtain ⟨A,hA,hS,hg⟩ := ht.resolve_left hung
  exact Galerkin_step hA hS hg


-- claim: H9-t3-4@1
/-- Theorem 3.4 with weak time derivatives for the continuous inverse Laplace solution (28).
Y₀ is f itself. The primitive used in (26) is formed by integration.
Condition 3.1 is expressed for an entire admissible mesh family. -/
theorem weak_corrected_wave
    (hk : 2 ≤ k) (hk' : k ≤ 6) (ha : 1 < α) (ha' : α < 2)
    (hm : sectorial L) (hc : margin k α a)
    (h₃₀ : atOne k (fun z => mu k u₀ z - 1)) (h₃₁ : criterion k 2 (velocityMoment k c))
    (h₃₂ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k j (waveMoment k j (b j))) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2), ∃ C : ℝ, 0 < C ∧
    ∀ T τ : ℝ, 0 < τ → allowed L k α a τ → ∀ n : ℕ, 0 < n → n*τ ≤ T →
    ∀ Y : ℕ → ℝ → H, WeakTimeDerivatives Y (k-1) T →
    IntegrableOn (weighted (n*τ) (α-2) (Y (k-1))) (Ioo 0 (n*τ)) →
    ∀ v Av u Au : H, graph L v Av → graph L u Au →
    ∀ U AU : ℕ → H, (∀ j ≤ n, graph L (U j) (AU j)) → U 0 = v → AU 0 = Av →
    (∀ j, 0 < j → j ≤ n →
      WaveStep k τ α (k-2) v Av u Au (fun i => Y i 0)
        (samples (timePrimitive (Y 0)) τ) U AU u₀ c b j) →
    ‖U n - mild L (k-1) α θ v Av u Au Y (n*τ)‖ ≤ C*τ^k *
      ((n*τ)^(α-k)*‖Av+Y 0 0‖ + (n*τ)^(α+1-k)*‖Au‖ +
        (∑ i ∈ range (k-2), (n*τ)^(α+(i:ℝ)+1-k)*‖Y (i+1) 0‖) +
        ∫ s in Ioo 0 (n*τ), (n*τ-s)^(α-2)*‖Y (k-1) s‖) := by
  filter_upwards [weak_wave_order hk hk' ha ha' hm hc h₃₀ h₃₁ h₃₂] with θ he
  obtain ⟨C,hC,he⟩ := he
  refine ⟨C,hC,fun _ τ hτ hs n hn ht Y hY hw => ?_⟩
  have hp := (hY.restrict ht).prolong hk (by positivity)
  have hD := prolong_last (show 1 ≤ k by omega) Y
  have h := he τ hτ hs n hn (prolong Y) hp (prolong_zero Y)
  rw [hD] at h
  exact h hw

#print axioms weak_corrected_wave

end NonLocalLib.Application.H9Continue
