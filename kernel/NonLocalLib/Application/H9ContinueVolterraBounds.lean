module

public import NonLocalLib.Application.H9ContinueVolterraSolution
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import NonLocalLib.Application.H9ContinueFirstAll
/-!
# H9 · Theorems 2.4 and 3.4 for every continuous solution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

open NonLocalLib.Application.H9Generating

variable [CompleteSpace E] {u₀ c : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

-- claim: H9-t2-4@1
/-- Theorem 2.4 for BDF orders one through six. The estimate is for
every continuous solution of the integrated equation, eliminating the
inversion parameter and the reference contour from the statement. -/
theorem volterra_subdiffusion
    (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 1)
    (hm : sectorial M) (h₁₆ : atOne k (fun z => mu k u₀ z - 1))
    (h₁₇ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k (j+1) (subMoment k j (b j))) :
    ∃ C : ℝ, 0 < C ∧
    ∀ T τ : ℝ, 0 < τ → ∀ n : ℕ, 0 < n → n*τ ≤ T →
    ∀ Y : ℕ → ℝ → E, WeakTimeDerivatives Y k T →
    IntegrableOn (weighted (n*τ) (α-1) (Y k)) (Ioo 0 (n*τ)) →
    ∀ v Av : E, graph M v Av →
    ∀ V : ℝ → E, VolterraSolution M α T v 0 (Y 0) V →
    ∀ U AU : ℕ → E, (∀ j ≤ n, graph M (U j) (AU j)) → U 0 = v → AU 0 = Av →
    (∀ j, 0 < j → j ≤ n →
      SubStep k τ α (k-2) v Av (init Y) (samples (Y 0) τ) U AU u₀ b j) →
    ‖U n - V (n*τ)‖ ≤ C*τ^k *
      ((n*τ)^(α-k)*‖Av+Y 0 0‖ +
        (∑ i ∈ range (k-1), (n*τ)^(α+(i:ℝ)+1-k)*‖Y (i+1) 0‖) +
        ∫ s in Ioo 0 (n*τ), (n*τ-s)^(α-1)*‖Y k s‖) := by
  obtain ⟨θ,h,C,hC,he⟩ := ((stable_sub hk hk' ha ha').and
    (all_subdiffusion hk hk' ha ha' hm h₁₆ h₁₇)).exists
  refine ⟨C,hC,fun T τ hτ n hn ht Y hY hw v Av hv V hV U AU hU h₀ ha₀ step => ?_⟩
  have hp := hτ.trans_le (on_grid hτ hn)
  have hD := (hY.restrict ht).last hp (sub_nonpos.mpr ha'.le) hw
  rw [(hV.restrict ht).eq_mild h hm (ha'.trans (by norm_num)) hk (hY.restrict ht)
    hD hv (graph.zero M) ⟨hp,le_rfl⟩]
  exact he T τ hτ n hn ht Y hY hw v Av hv U AU hU h₀ ha₀ step

theorem wave_sector (hk : 2 ≤ k) (hk' : k ≤ 6) (ha : 1 < α) (ha' : α < 2)
    (hc : margin k α a) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2), ∃ (cfl : Prop) (β : ℝ), Stable k α cfl β θ := by
  have ho : 1 ≤ k := by omega
  by_cases h : angleTest k α
  · filter_upwards [stable_angle ho hk' ha ha' h] with θ hs
    exact ⟨False,1,hs⟩
  obtain ⟨β,_,hh⟩ := stable_cfl ho hk' ha ha' (hc.resolve_left h).2
  filter_upwards [hh] with θ hs
  exact ⟨True,β,hs⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Submodule ℂ (H × H)}

-- claim: H9-t3-4@1
/-- Theorem 3.4 for both branches of Condition 3.1. The initial
velocity is u. The exact V solves the integrated diffusion-wave equation
with forcing Y₀. The BDF recurrence integrates Y₀ explicitly. -/
theorem volterra_wave
    (hk : 2 ≤ k) (hk' : k ≤ 6) (ha : 1 < α) (ha' : α < 2)
    (hm : sectorial L) (hc : margin k α a)
    (h₃₀ : atOne k (fun z => mu k u₀ z - 1)) (h₃₁ : criterion k 2 (velocityMoment k c))
    (h₃₂ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k j (waveMoment k j (b j))) :
    ∃ C : ℝ, 0 < C ∧
    ∀ T τ : ℝ, 0 < τ → allowed L k α a τ → ∀ n : ℕ, 0 < n → n*τ ≤ T →
    ∀ Y : ℕ → ℝ → H, WeakTimeDerivatives Y (k-1) T →
    IntegrableOn (weighted (n*τ) (α-2) (Y (k-1))) (Ioo 0 (n*τ)) →
    ∀ v Av u Au : H, graph L v Av → graph L u Au →
    ∀ V : ℝ → H, VolterraSolution L α T v u (Y 0) V →
    ∀ U AU : ℕ → H, (∀ j ≤ n, graph L (U j) (AU j)) → U 0 = v → AU 0 = Av →
    (∀ j, 0 < j → j ≤ n →
      WaveStep k τ α (k-2) v Av u Au (fun i => Y i 0)
        (samples (timePrimitive (Y 0)) τ) U AU u₀ c b j) →
    ‖U n - V (n*τ)‖ ≤ C*τ^k *
      ((n*τ)^(α-k)*‖Av+Y 0 0‖ + (n*τ)^(α+1-k)*‖Au‖ +
        (∑ i ∈ range (k-2), (n*τ)^(α+(i:ℝ)+1-k)*‖Y (i+1) 0‖) +
        ∫ s in Ioo 0 (n*τ), (n*τ-s)^(α-2)*‖Y (k-1) s‖) := by
  obtain ⟨θ,⟨cfl,β,h⟩,C,hC,he⟩ := ((wave_sector hk hk' ha ha' hc).and
    (weak_corrected_wave hk hk' ha ha' hm hc h₃₀ h₃₁ h₃₂)).exists
  refine ⟨C,hC,fun T τ hτ hs n hn ht Y hY hw v Av u Au hv hu V hV U AU hU h₀ ha₀ step => ?_⟩
  have hp := hτ.trans_le (on_grid hτ hn)
  have hD := (hY.restrict ht).last hp (sub_nonpos.mpr ha'.le) hw
  rw [(hV.restrict ht).eq_mild h hm ha' (by omega : 1 ≤ k-1) (hY.restrict ht)
    hD hv hu ⟨hp,le_rfl⟩]
  exact he T τ hτ hs n hn ht Y hY hw v Av u Au hv hu U AU hU h₀ ha₀ step

#print axioms volterra_subdiffusion
#print axioms volterra_wave

end NonLocalLib.Application.H9Continue
