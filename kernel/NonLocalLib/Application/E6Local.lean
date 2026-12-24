module

public import NonLocalLib.Kernel.PowerConcentration
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The extension weight in the limit σ → 2

The constant is from (3.4), p. 9. Theorem 10.2, pp. 38–39, uses this
normalization together with concentration on the lower vertical layer.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6
open NonLocalLib.Kernel.PowerConcentration Real Set Filter Topology

def coefficient (s : ℝ) := (2:ℝ)^(s-1)*Gamma (s/2) / Gamma (1-s/2)

theorem coefficient_eq {s : ℝ} (h : s < 2) :
    coefficient s / (2-s) = (2:ℝ)^(s-1)*Gamma (s/2) / (2*Gamma (1-s/2+1)) := by
  have pos : 0 < 1-s/2 := by linarith
  have nz := (Gamma_pos_of_pos pos).ne'
  have ds := sub_pos.mpr h
  rw [coefficient,Gamma_add_one pos.ne']
  field_simp

variable {σ : ℕ → ℝ}

-- claim: E6-t10-2@1
/-- Exact normalization limit in the proof of Theorem 10.2. The shift
of the Gamma function removes its pole before passage to the limit.
This result concerns the coefficient alone. -/
theorem normalizationLimit (hs : ∀ n, σ n < 2) (ts : Tendsto σ atTop (𝓝 2)) :
    Tendsto (fun n => coefficient (σ n) / (2-σ n)) atTop (𝓝 1) := by
  have g : ContinuousAt Gamma 1 := (differentiableAt_Gamma (fun m => by
    have : (0:ℝ) ≤ m := by positivity
    linarith)).continuousAt
  have a : Tendsto (fun n => σ n / 2) atTop (𝓝 1) := by
    simpa using ts.div_const 2
  have b : Tendsto (fun n => 1-σ n / 2+1) atTop (𝓝 1) := by
    simpa using (a.const_sub 1).add_const 1
  have p : Tendsto (fun n => (2:ℝ)^(σ n-1)) atTop (𝓝 2) := by
    have t := (tendsto_const_nhds (x := (2:ℝ))).rpow (ts.sub_const 1) (Or.inl (by norm_num))
    norm_num at t
    exact t
  have r := (p.mul (g.tendsto.comp a)).div ((g.tendsto.comp b).const_mul 2)
    (by simp : 2 * Gamma 1 ≠ 0)
  simp only [Function.comp_def,Gamma_one,mul_one,div_self (by norm_num : (2:ℝ) ≠ 0)] at r
  exact r.congr (fun n => (coefficient_eq (hs n)).symm)

#print axioms normalizationLimit

-- claim: E6-t10-2@1
/-- Concentration for varying scalar tests on the lower layer, including
the exact extension coefficient. Requires a uniform bound and eventual
uniform control near the boundary. These hypotheses on the tested gradients,
the contribution above the layer and the PDE limit are separate obligations. -/
theorem lowerLayer (hs : ∀ n, σ n < 2) (ts : Tendsto σ atTop (𝓝 2))
    {F : ℕ → ℝ → ℝ} (hf : ∀ n, ContinuousOn (F n) (Icc 0 1))
    {c B : ℝ} (hb : 0 ≤ B) (bound : ∀ n, ∀ y ∈ Ioc (0:ℝ) 1, |F n y-c| ≤ B)
    (near : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ y ∈ Ioc (0:ℝ) δ, |F n y-c| ≤ ε) :
    Tendsto (fun n => coefficient (σ n) *
      (∫ y in (0:ℝ)..1, y^(1-σ n) * F n y)) atTop (𝓝 c) := by
  have ta : Tendsto (fun n => 2-σ n) atTop (𝓝 0) := by simpa using ts.const_sub 2
  have val := NonLocalLib.Kernel.PowerConcentration.trace (fun n => sub_pos.mpr (hs n)) ta hf hb bound near
  have r := (normalizationLimit hs ts).mul val
  rw [one_mul] at r
  apply r.congr
  intro n
  simp only [average,weight,show 2-σ n-1 = 1-σ n by ring,mul_assoc,
    intervalIntegral.integral_const_mul]
  rw [← mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr (hs n)).ne']

#print axioms lowerLayer

end NonLocalLib.Application.E6
