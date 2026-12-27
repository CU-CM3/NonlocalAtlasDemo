module

public import NonLocalLib.Application.N16GainCommutator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · The cost of moving a cutoff is small in the test norm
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

theorem total_mono (hu : Reg a U) (h : b ≤ a) : total b U ≤ total a U :=
  integral_mono (hu.lower h).finite hu.finite (mass_mono h U)

theorem error_small (hs : 0 < s) (hl : s < 1) (ha : 0 < σ) (hb : σ < 1/2)
    (hk : Mask κ) (hu : Reg s U) (hv : Reg s V) {δ : ℝ} (hd : 0 < δ) :
    energy s (conv κ U) V - energy s U (conv κ V) ≤
      size κ * (δ⁻¹ * total s U + δ * total (s-σ) V) := by
  have hv' := hv.lower (sub_le_self s ha.le)
  have hr := right_int hk.mm (mass_meas _ hu.meas) hk.moment hu.finite
  have ht := left_int hk.mm (mass_meas _ hv'.meas) hk.moment hv'.finite
  obtain ⟨hi,he⟩ := error_integral hs hl hk hu hv
  rw [← he]
  have hh := integral_mono hi ((hr.const_mul δ⁻¹).add (ht.const_mul δ))
    (fun p => (le_abs_self _).trans (error_bound hs hl ha hb hk U V hd p))
  simp only [Pi.add_apply] at hh
  rw [integral_add (hr.const_mul δ⁻¹) (ht.const_mul δ),integral_const_mul,
    integral_const_mul,right_eq hr,left_eq ht] at hh
  have ha' := total_nn s U
  have hb' := total_nn (s-σ) V
  unfold total at ha' hb' ⊢
  unfold size
  linarith only [hh,mul_nonneg (inv_nonneg.mpr hd.le) ha',mul_nonneg hd.le hb']

def localCost (c : ℝ) (κ : X → ℂ) := size κ + c * (1 + (size κ)^2)

theorem localCost_pos (hc : 0 < c) (κ : X → ℂ) : 0 < localCost c κ :=
  add_pos (size_pos κ) (by positivity)

theorem localized (hs : 0 < s) (hl : s < 1) (ha : 0 < σ) (hb : σ < 1/2)
    (hk : Mask κ) (hu : Reg s U) (hv : Reg s V)
    (hm : Measurable (conv κ V)) (hc : 0 < c) (hf : Reg (σ-s) F)
    (he : energy s U (conv κ V) = c * load F (conv κ V)) {δ : ℝ} (hd : 0 < δ) :
    energy s (conv κ U) V ≤ δ⁻¹ * (size κ * total s U + c * total (σ-s) F) +
      δ * localCost c κ * total (s-σ) V := by
  obtain ⟨hv',hb'⟩ := hk.bound (show -1 ≤ s-σ by linarith)
    (show s-σ ≤ 1 by linarith) (hv.lower (sub_le_self s ha.le)) hm rfl
  have hf' : Reg (-(s-σ)) F := by rwa [neg_sub]
  have hh := (le_abs_self _).trans (load_bound hd hf' hv')
  rw [neg_sub] at hh
  change total _ _ ≤ _ * total _ _ at hb'
  have h := error_small hs hl ha hb hk hu hv hd
  rw [he] at h
  unfold localCost
  linarith only [h,mul_le_mul_of_nonneg_left hh hc.le,
    mul_le_mul_of_nonneg_left hb' (mul_nonneg hd.le hc.le),
    mul_nonneg (mul_nonneg hd.le hc.le) (total_nn (s-σ) V)]

#print axioms localized

end NonLocalLib.Application.N16.Gain
