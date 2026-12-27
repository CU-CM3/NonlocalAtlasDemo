module

public import NonLocalLib.Application.N16GainFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Compact real cutoffs give admissible convolution masks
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

theorem hat_herm (g : X → ℝ) (ξ : X) : hat g (-ξ) = conj (hat g ξ) := by
  have hi := C9.Dirichlet.reflect_integral (complexify g) (-ξ)
  simpa [hat,complexify] using! hi

theorem hat_schwartz (hd : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    ∃ f : 𝓢(X,ℂ), hat g = (f : X → ℂ) := by
  let f := (complex_compact hk).toSchwartzMap (complex_smooth hd)
  exact ⟨𝓕 f, (SchwartzMap.fourier_coe f).symm⟩

theorem hat_mask (hd : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) : Mask (hat g) := by
  obtain ⟨f,hf⟩ := hat_schwartz hd hk
  refine ⟨hf.symm ▸ f.continuous.measurable,?_,hat_herm g⟩
  rw [hf]
  have hm : Measurable (major (f : X → ℂ)) := by unfold major rad; fun_prop
  apply ((f.integrable.norm.add (f.integrable_pow_mul volume 2)).const_mul (4:ℝ)).mono'
    hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (major_nn _ _),major,mul_assoc,Pi.add_apply]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold rad
  rcases le_total 1 ‖x‖ with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [max_eq_left h,one_pow,one_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem inverse (hd : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (x : X) :
    (∫ y, fourierChar ⟪y,x⟫ • hat g y) = (g x:ℂ) := by
  let f := (complex_compact hk).toSchwartzMap (complex_smooth hd)
  have he : (𝓕⁻ (𝓕 f) : 𝓢(X,ℂ)) = f := by simp
  have h := congrArg (fun F : 𝓢(X,ℂ) => F x) he
  simp only [SchwartzMap.fourierInv_coe,SchwartzMap.fourier_coe,Real.fourierInv_eq] at h
  exact h

theorem reflected_hat (hd : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (ξ x : X) :
    𝓕 (fun y => hat g (ξ-y)) x = (fourierChar (-⟪x,ξ⟫) : ℂ) * (g x:ℂ) := by
  rw [Real.fourier_eq,← integral_sub_left_eq_self
    (fun y => fourierChar (-⟪y,x⟫) • hat g (ξ-y)) volume ξ,← inverse hd hk x,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [sub_sub_cancel,inner_sub_left,real_inner_comm x ξ,neg_sub,
    sub_eq_add_neg, add_comm ⟪y,x⟫, AddChar.map_add_eq_mul,Circle.smul_def,Circle.smul_def]
  simp [mul_assoc]

end NonLocalLib.Application.N16.Gain
