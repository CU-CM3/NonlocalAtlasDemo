module

public import NonLocalLib.Kernel.SliceMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The radial mass entering the fracture coefficients -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {J : ℝ → ℝ} {K C : ℝ} {U : Set (Body d)}

open Module Metric MeasureTheory.Measure NonLocalLib.Kernel.Isotropic

variable {k : ℝ → ℝ}

def quotient (J : ℝ → ℝ) (r : ℝ) := if r < 1 then J r / r else 0

def radialMass (d : ℕ) (J : ℝ → ℝ) := ∫ r in Ioo (0:ℝ) 1, r^d * J r

theorem quotient_meas (hj : Measurable J) : Measurable (quotient J) :=
  Measurable.ite measurableSet_Iio (hj.div measurable_id) measurable_const

theorem quotient_trace (d : ℕ) [NeZero d] (J : ℝ → ℝ) :
    (∫ ξ : Body d, quotient J ‖ξ‖ * ‖ξ‖^2) =
    d * volume.real (ball (0 : Body d) 1) * radialMass d J := by
  have h := integral_fun_norm_addHaar (volume : Measure (Body d))
    (fun r : ℝ => quotient J r * r^2)
  simp only [Body,finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul] at h
  refine h.trans ?_
  rw [mul_assoc]
  congr 2
  have he : Ioo (0:ℝ) 1 = Set.Ioi 0 ∩ Set.Iio 1 := by ext; simp
  rw [radialMass,he,← setIntegral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have h₀ : 0 < x := hx
  by_cases hx' : x < 1
  · rw [Set.indicator_of_mem (show x ∈ Iio (1:ℝ) from hx')]
    have hg : x^d = x^(d-1)*x := by rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos d)]
    simp only [quotient,hx',ite_true,hg]
    field_simp
  · simp [quotient,hx',Set.indicator]

theorem quotient_identity (J : ℝ → ℝ) (q x y ξ : Body d) :
    quotient J ‖ξ‖ * (⟪x,ξ⟫*⟪y,ξ⟫) =
    (ball (0:Body d) 1).indicator (fun ξ =>
      J ‖ξ‖ * ‖ξ‖ * (⟪x,direction q ξ⟫*⟪y,direction q ξ⟫)) ξ := by
  by_cases hz : ξ = 0
  · simp [hz]
  have h := norm_pos_iff.mpr hz
  by_cases hx : ‖ξ‖ < 1
  · rw [Set.indicator_of_mem (show ξ ∈ ball (0:Body d) 1 by simpa using hx)]
    simp only [quotient,hx,ite_true,direction,hz,ite_false,real_inner_smul_right]
    field_simp
  · simp [quotient,hx,Set.indicator]

#print axioms quotient_meas
#print axioms quotient_trace
#print axioms quotient_identity
end NonLocalLib.Kernel.SliceLimit
