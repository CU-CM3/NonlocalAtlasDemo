module

public import NonLocalLib.Application.E6ChangeDilate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Compact tests pulled back by a positive time change
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Clock

open E6TimePairing Spectral Module
open scoped ContDiff

variable {Y : Type*} [NormedAddCommGroup Y] {a b c : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ m : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {U V : ℝ≥0 → State E} {f g : State E}
    {φ : ℝ × E → ℝ}

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem test_change (hc : 0 < c) (hd : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (hz : ∀ t, t ∉ Ioo a b → ∀ x, φ (t,x) = 0) :
    ∃ ψ : ℝ × E → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      (∀ t, t ∉ Ioo (c*a) (c*b) → ∀ x, ψ (t,x) = 0) ∧
      (∀ t, slice ψ (c*t) = slice φ t) ∧
      (∀ t x, dt φ t x = c * dt ψ (c*t) x) := by
  let L : (ℝ × E) →L[ℝ] ℝ × E :=
    (c⁻¹ • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)
  let ψ := φ ∘ L
  have he (t : ℝ) (x : E) : L (c*t,x) = (t,x) := by
    change (c⁻¹*(c*t),x) = _
    rw [inv_mul_cancel_left₀ hc.ne']
  have h0 : L (1,0) = c⁻¹ • ((1,0) : ℝ × E) := by
    change (c⁻¹*1,(0:E)) = _
    simp
  have hk' : HasCompactSupport ψ := hk.comp_homeomorph
    ((Homeomorph.mulLeft₀ c⁻¹ (inv_ne_zero hc.ne')).prodCongr (Homeomorph.refl E))
  refine ⟨ψ,hd.comp L.contDiff,hk',?_,?_,?_⟩
  · intro s hs x
    let t := c⁻¹*s
    have he' : c*t = s := mul_inv_cancel_left₀ hc.ne' _
    have hn : t ∉ Ioo a b := fun h => hs (he' ▸ (show c*t ∈ Ioo (c*a) (c*b) from
      ⟨mul_lt_mul_of_pos_left h.1 hc,mul_lt_mul_of_pos_left h.2 hc⟩))
    exact hz t hn x
  · intro t
    funext x
    simp only [slice,ψ,Function.comp_apply,he]
  intro t x
  unfold dt ψ
  rw [fderiv_comp (c*t,x) (hd.differentiable (by norm_num) _) L.differentiable.differentiableAt,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,he,h0,map_smul,smul_eq_mul,
    mul_inv_cancel_left₀ hc.ne']

#print axioms test_change

end Clock

end NonLocalLib.Application.E6Continue
