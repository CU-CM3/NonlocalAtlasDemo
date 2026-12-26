module

public import NonLocalLib.Application.H9ContinueVolterraInvert
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Fractional integration under a vertical inversion integral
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

def fracI (α : ℝ) (u : ℝ → E) (t : ℝ) :=
  ∫ s in Ioo 0 t, gammaWeight α s • u (t-s)

def modulate (α δ s y : ℝ) := damped α (line δ y) s

theorem modulation_phase (α δ s y : ℝ) :
    modulate α δ s y = exp (-((y:ℂ)*I*s)) * damped α δ s := by
  rw [modulate,damped,damped,← mul_assoc,← exp_add]
  congr 2
  unfold line
  ring

theorem mixed_integrable (ha : 0 < α) (hd : 0 < δ)
    {f : ℝ → E} (hf : Integrable f) :
    Integrable (fun q : ℝ × ℝ => modulate α δ q.1 q.2 • f q.2) (volume.prod volume) := by
  have hi := (damped_integrable ha (by simpa using hd : 0 < (δ:ℂ).re)).smul_prod hf
  let P := fun q : ℝ × ℝ => exp (-((q.2:ℂ)*I*q.1))
  have hp : Continuous P := by unfold P; fun_prop
  have he (q : ℝ × ℝ) : ‖P q‖ = 1 := by
    simp [P,norm_exp]
  simp_rw [modulation_phase,mul_smul]
  refine hi.mono ((hp.aestronglyMeasurable).smul hi.aestronglyMeasurable) ?_
  filter_upwards with q
  rw [norm_smul,he,one_mul]

theorem modulation_exp (α δ s y t : ℝ) (F : ℂ → E) :
    gammaWeight α s • (I • exponential (t-s) F (line δ y)) =
      modulate α δ s y • (I • exponential t F (line δ y)) := by
  rw [modulate,damped,exponential,exponential,ofReal_sub,sub_mul,sub_eq_add_neg,
    exp_add,mul_comm (s:ℂ) (line δ y)]
  simp only [smul_smul]
  congr 1
  ring

theorem Decay.frac_bromwich [CompleteSpace E] (h : Decay F θ p C) (ha : 0 < α) (hd : 0 < δ) (t : ℝ) :
    fracI α (fun t => bromwich δ t F) t =
      bromwich δ t (fun z => scalarMode α z • F z) := by
  have htrunc : fracI α (fun u => bromwich δ u F) t =
      ∫ s, gammaWeight α s • bromwich δ (t-s) F := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    dsimp only
    rcases le_or_gt s 0 with hx|hx
    · rw [gamma_causal α hx,zero_smul]
    · rw [h.causal hd (sub_nonpos.mpr (le_of_not_gt (fun ht => hs ⟨hx,ht⟩))),smul_zero]
  rw [htrunc]
  let f := fun y => I • exponential t F (line δ y)
  let g := fun s y => modulate α δ s y • f y
  have hi : Integrable (Function.uncurry g) (volume.prod volume) :=
    mixed_integrable ha hd (h.vertical_integrable hd t)
  have h₁ (s : ℝ) : gammaWeight α s • bromwich δ (t-s) F =
      normalization • (∫ y, g s y) := by
    rw [bromwich,smul_comm,← integral_smul]
    simp_rw [modulation_exp]
    rfl
  have h₂ (y : ℝ) : (∫ s, g s y) =
      I • exponential t (fun z => scalarMode α z • F z) (line δ y) := by
    have hz : 0 < (line δ y).re := by simpa [line] using hd
    unfold g modulate f
    rw [integral_smul_const,gamma_laplace ha hz]
    simp only [exponential,smul_smul]
    congr 1
    ring
  simp_rw [h₁]
  rw [integral_smul,integral_integral_swap hi]
  simp_rw [h₂]
  rfl

#print axioms Decay.frac_bromwich

end NonLocalLib.Application.H9Continue
