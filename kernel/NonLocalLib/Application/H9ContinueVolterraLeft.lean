module

public import NonLocalLib.Application.H9ContinueVolterraCausal
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Inverse transform of the left resolvent identity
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

variable {x y : E}

theorem graph.left_mode (h : Stable k α cfl β θ) (hm : sectorial M)
    (hxy : graph M x y) (hz : z ∈ sectorPoints θ) (m : ℕ) :
    continuousMode M m α z x - (scalarMode α z • continuousMode M m α z) y =
      scalarMode (m+α) z • x := by
  have hr := (hm.slit _ (h.sector_power hz)).spec
  have hn := slitPlane_ne_zero (h.sector_slit hz)
  have he : scalarMode α z * z^(α:ℂ) = 1 := by
    rw [scalarMode,ofReal_neg,← Complex.cpow_add _ _ hn,neg_add_cancel,cpow_zero]
  have hx := congrArg (fun w => (scalarMode α z * (z⁻¹)^m) • w) (hr.left x y hxy)
  rw [map_sub,map_smul,smul_sub,smul_smul,mul_right_comm,he,one_mul,scalar_power hn] at hx
  rw [continuousMode,clm_smul,clm_smul,clm_smul,smul_smul,scalar_power hn]
  exact hx

variable [CompleteSpace E]

/-- Integrated left resolvent identity for an arbitrary graph pair.
It needs no assumption of an inverse for the time evolution. -/
theorem graph.left_impulse (h : Stable k α cfl β θ) (hm : sectorial M)
    (hxy : graph M x y) (hn : 1 ≤ m) (t : ℝ) :
    H9Continue.impulse M m α t x - (fracI α (H9Continue.impulse M m α) t) y =
      gammaWeight (m+α) t • x := by
  obtain ⟨C,hC⟩ := mode_decay h hm hn
  have hd := hC.scaled h.pos h.sector_slit
  let X := fun r => I • exponential t
    (fun z => scalarMode α z • continuousMode M m α z) (line 1 r)
  let Y := fun r => I • exponential t (continuousMode M m α) (line 1 r)
  let Z := fun r => I • exponential t (scalarMode (m+α)) (line 1 r)
  have hi : Integrable X := hd.vertical_integrable zero_lt_one t
  have hj : Integrable Y := hC.vertical_integrable zero_lt_one t
  have hi' : Integrable (fun r => X r y) := (ContinuousLinearMap.apply ℂ E y).integrable_comp hi
  have hj' : Integrable (fun r => Y r x) := (ContinuousLinearMap.apply ℂ E x).integrable_comp hj
  have hg : (∫ r, Y r x) - (∫ r, X r y) = (∫ r, Z r) • x := by
    rw [← integral_sub hj' hi',← integral_smul_const]
    apply integral_congr_ae
    filter_upwards with r
    have hz : line 1 r ∈ sectorPoints θ := right_sector h.angle (by simp [line])
    have hx := graph.left_mode h hm hxy hz m
    rw [clm_smul] at hx
    simp only [X,Y,Z,exponential,clm_smul,← smul_sub,hx,smul_eq_mul,mul_smul]
  rw [← ContinuousLinearMap.integral_apply hj,← ContinuousLinearMap.integral_apply hi] at hg
  unfold H9Continue.impulse
  rw [hC.frac_bromwich h.pos zero_lt_one t,← scalar_inverse h hC.order zero_lt_one t,
    bromwich,bromwich,bromwich,clm_smul,clm_smul,← smul_sub]
  exact congrArg (fun w => normalization • w) hg |>.trans (smul_smul _ _ _)

#print axioms graph.left_impulse

end NonLocalLib.Application.H9Continue
