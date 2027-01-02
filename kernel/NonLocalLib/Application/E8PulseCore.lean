module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseFunction
public import NonLocalLib.Application.E8PulsePhysical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · A dense linear class of bounded energy data
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

variable {x y p q : X} {u w : ℝ → X} {g f : H}

def initial (J : X →L[ℝ] H) : Submodule ℝ X where
  carrier := {x | ∃ p k, p ∈ bounded k J ∧ J.adjoint (J p) = x}
  zero_mem' := by
    refine ⟨0,0,?_,by rw [map_zero,map_zero]⟩
    change ∀ᵐ z ∂(volume : Measure ℝ), |J 0 z| ≤ (↑(0:ℕ) : ℝ)
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with z he
    simp
  add_mem' := by
    rintro _ _ ⟨p,k,hp,rfl⟩ ⟨q,l,hq,rfl⟩
    refine ⟨p+q,k+l,?_,by rw [map_add,map_add]⟩
    change ∀ᵐ z ∂(volume : Measure ℝ), |J (p+q) z| ≤ ((k+l:ℕ):ℝ)
    rw [map_add,Nat.cast_add]
    filter_upwards [hp,hq,Lp.coeFn_add (J p) (J q)] with z h₁ h₂ he
    rw [he,Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  smul_mem' := by
    rintro d _ ⟨p,k,hp,rfl⟩
    obtain ⟨l,hl⟩ := exists_nat_ge (|d| * k)
    refine ⟨d • p,l,?_,by rw [map_smul,map_smul]⟩
    change ∀ᵐ z ∂(volume : Measure ℝ), |J (d • p) z| ≤ (l:ℝ)
    rw [map_smul]
    filter_upwards [hp,Lp.coeFn_smul d (J p)] with z h₁ he
    rw [he,Pi.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans hl

theorem dense (hj : Realizes α c J) : Dense (initial J : Set X) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  have h₀ : J x = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    have h : J.adjoint (J x) = 0 := by
      apply separate hj
      intro z hz
      have he := ((initial J).mem_orthogonal _).mp hx _ ⟨z,1,hz,rfl⟩
      rw [ContinuousLinearMap.adjoint_inner_left] at he
      rw [ContinuousLinearMap.adjoint_inner_right,he]
    rw [← ContinuousLinearMap.adjoint_inner_right,h,inner_zero_right]
  apply separate hj
  intro z _
  rw [hj.pair,h₀,← map_zero J,← hj.pair,inner_zero_right]

theorem regular (hj : Realizes α c J) (hx : x ∈ initial J) :
    ∃ p g k, Pair J x p g ∧ p ∈ bounded k J := by
  obtain ⟨z,k,hz,rfl⟩ := hx
  obtain ⟨p,hp⟩ := (hj.space _).mp (transform_mem hj.weight (hj.mem z))
  refine ⟨p,J z,k,⟨rfl,by rw [hp]; exact transform_ae _⟩,?_⟩
  change ∀ᵐ t ∂(volume : Measure ℝ), |J p t| ≤ (k:ℝ)
  rw [hp]
  filter_upwards [hz,transform_ae (J z)] with t ht he
  have h := law_one.norm_sub_le (J z t) 0
  rw [he]
  simp only [Real.arsinh_zero,sub_zero,Real.norm_eq_abs,NNReal.coe_one,one_mul] at h
  exact h.trans ht

end NonLocalLib.Application.E8.Pulse
