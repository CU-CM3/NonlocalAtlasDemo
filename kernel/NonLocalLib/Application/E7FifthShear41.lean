module

public import NonLocalLib.Application.E7FifthSymbol41
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Rotating the calibrated integral into physical jumps

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 4–6 and 11–12.
Apply Tonelli in the Fourier variables and the shear (h,x) ↦ (h+x,x).
This proves both finite physical energy and its exact normalization.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Dissipation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R ρ H₀ m ℓ θ F : ℝ} {f g W φ : E → ℝ}

open E6Continue.Spectral E6Conservation FourierTransform SchwartzMap
variable {v : Waves E} {σ : ℝ}

def shear (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    E × E ≃ᵐ E × E where
  toFun := fun p => (p.1+p.2,p.2)
  invFun := fun p => (p.1-p.2,p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd

omit [Nontrivial E] in
theorem section_int (hv : ⇑v =ᵐ[volume] complexify u) (b : ℝ) (z : E) :
    Integrable (fun x => diff b u (shear E (z,x))) := by
  have hi := Lp.memLp (shift z v - v)
  have hh := ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi).congr
    (wave_gap hv z)
  have he (x : E) : diff b u (shear E (z,x)) =
      radial (b+2) z * (u (x+z)-u x)^2 := by
    change radial (b+2) (z+x-x) * (u (z+x)-u x)^2 = _
    rw [add_sub_cancel_right,add_comm x z]
  simp_rw [he]
  exact hh.const_mul _

theorem section_eq (hv : ⇑v =ᵐ[volume] complexify u) (hb : b+2 = exponent E σ) (z : E) :
    (∫ ξ, term σ v (z,ξ)) =
      coefficient E σ * (∫ x, diff b u (shear E (z,x))) := by
  rw [horizontal hv σ z,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change coefficient E σ * radial (exponent E σ) z * (u (x+z) - u x)^2 =
    coefficient E σ * (radial (b+2) (z+x-x) * (u (z+x)-u x)^2)
  rw [hb,add_sub_cancel_right,add_comm x z,mul_assoc]

theorem calibrated_jump (hσ : σ ∈ Ioo (0:ℝ) 2) (hb : b+2 = exponent E σ)
    (hm : Measurable u) (hv : ⇑v =ᵐ[volume] complexify u) (hi : Integrable (fractional σ v)) :
    Integrable (diff b u) (pairs E) ∧
      coefficient E σ * diss b u = ∫ ξ, fractional σ v ξ := by
  have hT : MeasurePreserving (shear E) (pairs E) (pairs E) :=
    measurePreserving_add_prod volume volume
  have hf : Measurable (diff b u) :=
    ((measurable_fst.sub measurable_snd).norm.pow_const _).mul
      (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).pow_const _)
  have h₁ := spectral_int hσ hi
  have h₂ : Integrable (diff b u ∘ shear E) (pairs E) := by
    refine (integrable_prod_iff (hf.comp (shear E).measurable).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (section_int hv b),?_⟩
    apply (h₁.integral_prod_left.const_mul (coefficient E σ)⁻¹).congr
    apply Eventually.of_forall
    intro z
    simp only [section_eq hv hb,inv_mul_cancel_left₀ (coefficient_pos hσ).ne',
      Function.comp_apply,Real.norm_of_nonneg (diff_nn _ _ _)]
  refine ⟨(hT.integrable_comp_emb (shear E).measurableEmbedding).mp h₂,?_⟩
  have hh : (∫ ξ, fractional σ v ξ) = ∫ p, term σ v p ∂pairs E := by
    rw [integral_prod_symm _ h₁]
    simp_rw [vertical hσ]
  rw [hh,integral_prod _ h₁,diss,← hT.integral_comp (shear E).measurableEmbedding]
  have h₃ : Integrable (fun p => diff b u (shear E p)) (pairs E) := h₂
  rw [integral_prod _ h₃]
  simp_rw [section_eq hv hb,integral_const_mul]

#print axioms calibrated_jump

end Dissipation

end NonLocalLib.Application.E7Fifth
