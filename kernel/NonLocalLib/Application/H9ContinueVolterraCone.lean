module

public import NonLocalLib.Application.H9ContinueErrorScheme
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The sector, its vertical patches and a general decay hypothesis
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

theorem cone_sector (hθ : Real.pi / 2 < θ) (hθ' : θ < Real.pi) (hne : z ≠ 0)
    (hx : -tilt θ * |z.im| ≤ z.re) : z ∈ sectorPoints θ := by
  have hp := Real.pi_div_two_pos.trans hθ
  have hs := Real.sin_pos_of_pos_of_lt_pi hp hθ'
  have ha := abs_arg_le_pi z
  have hz := norm_pos_iff.mpr hne
  have hc : ‖z‖ * Real.cos |arg z| = z.re := by rw [Real.cos_abs,norm_mul_cos_arg]
  have hi : ‖z‖ * Real.sin |arg z| = |z.im| := by
    rw [← norm_mul_sin_arg,abs_mul,abs_of_pos hz]
    have h : 0 ≤ Real.sin |arg z| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) ha
    rcases le_total 0 (arg z) with h'|h'
    · rw [abs_of_nonneg h'] at h ⊢
      rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h',Real.sin_neg] at h ⊢
      rw [abs_of_nonpos (neg_nonneg.mp h)]
  have hu : |arg z| ≤ θ := by
    by_contra! hh
    have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hh)
      (show |arg z|-θ < Real.pi by linarith only [hp,ha])
    rw [Real.sin_sub] at hpos
    have hhh := mul_pos hz hpos
    rw [tilt,neg_div,neg_neg,div_mul_eq_mul_div,div_le_iff₀ hs] at hx
    rw [← hc,← hi] at hx
    linarith only [hhh,hx]
  exact ⟨_,_,hz,hu,norm_mul_exp_arg_mul_I z⟩

theorem right_sector (hθ : Real.pi / 2 < θ)
    (hz : 0 < z.re) : z ∈ sectorPoints θ := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  exact ⟨_,_,norm_pos_iff.mpr hn,(abs_arg_le_pi_div_two_iff.mpr hz.le).trans hθ.le,
    norm_mul_exp_arg_mul_I z⟩

theorem Sector.patch_sector (g : Sector τ δ R θ) (hs : s = 1 ∨ s = -1) :
    patch δ R (s*θ) ⊆ sectorPoints θ := by
  intro z hz
  obtain ⟨h₁,_,h₃⟩ := g.side_patch hs hz
  have h : |z.im| = s*z.im := by
    rcases hs with rfl|rfl
    · rw [one_mul] at h₁ ⊢
      exact abs_of_nonneg h₁
    · rw [neg_one_mul] at h₁ ⊢
      exact abs_of_nonpos (neg_nonneg.mp h₁)
  apply cone_sector g.angle g.limit
  · intro he
    have hh := h₃ (by simp [he])
    simp [he] at hh
  rw [h]
  exact g.cone_patch hs hz

structure Decay (F : ℂ → E) (θ p C : ℝ) : Prop where
  angle : Real.pi / 2 < θ
  limit : θ < Real.pi
  order : 1 < p
  pos : 0 < C
  diff : DifferentiableOn ℂ F (sectorPoints θ)
  bound : ∀ z ∈ sectorPoints θ, ‖F z‖ ≤ C * ‖z‖^(-p)

theorem Decay.right (h : Decay F θ p C) (hz : 0 < z.re) :
    ‖F z‖ ≤ C * ‖z‖^(-p) :=
  h.bound _ (right_sector h.angle hz)

#print axioms Sector.patch_sector

end NonLocalLib.Application.H9Continue
