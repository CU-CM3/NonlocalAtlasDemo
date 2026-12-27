module

public import NonLocalLib.Application.N16GainExtension
public import NonLocalLib.Application.C10PairDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · All first derivative symbols at the gained order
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

variable {K S T : Set (C9.Space n)}

open C7Weighted

variable {ℓ : (C9.Space n → ℝ) → ℝ}

open C9.Dirichlet (Field trans)

def slope (v ξ : X) : ℂ := Complex.I * (↑(2*π) : ℂ) * ⟪ξ,v⟫

def gradWave (u : X → ℝ) (v ξ : X) : ℂ := slope v ξ * hat u ξ

theorem slope_skew (v ξ : X) : conj (slope v ξ) = -slope v ξ := by
  simp only [slope,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul]

theorem slope_bound (v ξ : X) : ‖slope v ξ‖ ≤ (2*π*‖v‖)*W 1 ξ := by
  rw [slope,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),mul_assoc (2*π) ‖v‖, W, Real.rpow_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_inner_le_norm ξ v).trans
    ((mul_le_mul_of_nonneg_right (rad_norm ξ) (norm_nonneg v)).trans_eq (mul_comm _ _))

theorem grad_herm (u : X → ℝ) (v ξ : X) : gradWave u v (-ξ) = conj (gradWave u v ξ) := by
  simp only [gradWave,hat_herm,map_mul,slope_skew]
  simp [slope]

theorem grad_reg (hu : H a u) (v : X) : Reg (a-1) (gradWave u v) := by
  have hm : Measurable (gradWave u v) := by
    have h : Measurable (hat u) := Reg.meas hu
    unfold gradWave slope
    fun_prop
  refine ⟨hm,((Reg.finite hu).const_mul ((2*π*‖v‖)^2)).mono'
    (mass_meas _ hm).aestronglyMeasurable ?_⟩
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (mass_nn _ _ _),mass,mass,gradWave,norm_mul,← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (W_pos _ _).le (by positivity))
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (slope_bound _ _) (norm_nonneg _)) (W_pos _ _).le).trans_eq ?_
  have hw := W_add (a-1) 1 ξ
  rw [sub_add_cancel] at hw
  rw [hw]
  ring

theorem Reg.l2 (ha : 0 ≤ a) (hu : Reg a U) : MemLp U 2 volume :=
  (memLp_two_iff_integrable_sq_norm hu.meas.aestronglyMeasurable).mpr (hu.plain ha)

theorem grad_field (ha : 1 ≤ a) (hu : H a u) (v : X) :
    ∃ G : Field n, (trans n G : X → ℂ) =ᵐ[volume] gradWave u v := by
  have h := (grad_reg hu v).l2 (sub_nonneg.mpr ha)
  let V := h.toLp (gradWave u v)
  have he : (V : X → ℂ) =ᵐ[volume] gradWave u v := h.coeFn_toLp
  have hh : C9.Dirichlet.Herm V := by
    filter_upwards [he,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae he]
      with ξ h₁ h₂
    change V (-ξ) = _ at h₂
    rw [h₁,h₂,grad_herm,starRingEnd_self_apply]
  refine ⟨C9.Dirichlet.decode n V,?_⟩
  rw [C9.Dirichlet.decode_right hh]
  exact he

#print axioms grad_field

end NonLocalLib.Application.N16.Gain
