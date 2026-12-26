module

public import NonLocalLib.Application.H9ContinueErrorPrimitive
public import NonLocalLib.Application.H9ContinueErrorMargin
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H9 · Full estimates against the inverse Laplace solutions (11) and (28)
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

theorem TimeDerivatives.restrict {Y : ℕ → ℝ → E} (h : TimeDerivatives Y k T) (ht : t ≤ T) :
    TimeDerivatives Y k t :=
  ⟨fun j hj => (h.cont j hj).mono (Icc_subset_Icc le_rfl ht),
    fun j hj s hs => h.deriv j hj s (Ioo_subset_Ioo le_rfl ht hs)⟩

variable [CompleteSpace E]

-- claim: H9-t2-4@1
/-- Theorem 2.4 for the inverse Laplace solution (11). In the
derivative sum i=0,...,k−2 indexes ℓ=i+1. The constant is chosen
before the final time, the mesh and the forcing. -/
theorem corrected_subdiffusion
    (hk : 2 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 1)
    (hm : sectorial M) (h₁₆ : atOne k (fun z => mu k u₀ z - 1))
    (h₁₇ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k (j+1) (subMoment k j (b j))) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2), ∃ C : ℝ, 0 < C ∧
    ∀ T τ : ℝ, 0 < τ → ∀ n : ℕ, 0 < n → n*τ ≤ T →
    ∀ Y : ℕ → ℝ → E, TimeDerivatives Y k T →
    IntegrableOn (weighted (n*τ) (α-1) (Y k)) (Ioo 0 (n*τ)) →
    ∀ v Av : E, graph M v Av →
    ∀ U AU : ℕ → E, (∀ j ≤ n, graph M (U j) (AU j)) → U 0 = v → AU 0 = Av →
    (∀ j, 0 < j → j ≤ n →
      SubStep k τ α (k-2) v Av (init Y) (samples (Y 0) τ) U AU u₀ b j) →
    ‖U n - mild M k α θ v Av 0 0 Y (n*τ)‖ ≤ C*τ^k *
      ((n*τ)^(α-k)*‖Av+Y 0 0‖ +
        (∑ i ∈ range (k-1), (n*τ)^(α+(i:ℝ)+1-k)*‖Y (i+1) 0‖) +
        ∫ s in Ioo 0 (n*τ), (n*τ-s)^(α-1)*‖Y k s‖) := by
  filter_upwards [sub_order hk hk' ha ha' hm h₁₆ h₁₇] with θ he
  obtain ⟨C,hC,he⟩ := he
  exact ⟨C,hC,fun _ τ hτ n hn ht Y hY =>
    he τ hτ n hn Y (hY.restrict ht)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Submodule ℂ (H × H)}

-- claim: H9-t3-4@1
/-- Theorem 3.4 for the continuous inverse Laplace solution (28).
Y₀ is f itself. The primitive used in (26) is formed by integration.
Condition 3.1 is expressed for an entire admissible mesh family. -/
theorem corrected_wave
    (hk : 2 ≤ k) (hk' : k ≤ 6) (ha : 1 < α) (ha' : α < 2)
    (hm : sectorial L) (hc : margin k α a)
    (h₃₀ : atOne k (fun z => mu k u₀ z - 1)) (h₃₁ : criterion k 2 (velocityMoment k c))
    (h₃₂ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k j (waveMoment k j (b j))) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2), ∃ C : ℝ, 0 < C ∧
    ∀ T τ : ℝ, 0 < τ → allowed L k α a τ → ∀ n : ℕ, 0 < n → n*τ ≤ T →
    ∀ Y : ℕ → ℝ → H, TimeDerivatives Y (k-1) T →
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
  filter_upwards [wave_order hk hk' ha ha' hm hc h₃₀ h₃₁ h₃₂] with θ he
  obtain ⟨C,hC,he⟩ := he
  refine ⟨C,hC,fun _ τ hτ hs n hn ht Y hY hw => ?_⟩
  have hp := (hY.restrict ht).prolong hk (by positivity)
  have hD := prolong_last (show 1 ≤ k by omega) Y
  have h := he τ hτ hs n hn (prolong Y) hp (prolong_zero Y)
  rw [hD] at h
  exact h hw

#print axioms corrected_subdiffusion
#print axioms corrected_wave

end NonLocalLib.Application.H9Continue
