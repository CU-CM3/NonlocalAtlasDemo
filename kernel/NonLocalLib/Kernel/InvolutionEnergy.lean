module

public import NonLocalLib.Kernel.WeightedLength
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quadratic coupling by an isometric involution

The paired energy is one quarter of the squared norm of the sum.
The derivative is represented by that sum. A measure-preserving
involution of the domain supplies such a pairing on L².
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.InvolutionEnergy

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (J : E →ₗᵢ[ℝ] E)

def response (Y : E) := Y + J Y

def energy (Y : E) := ‖response J Y‖^2 / 4

theorem symmetric (hj : Function.Involutive J) (Y Z : E) :
    ⟪J Y,Z⟫ = ⟪Y,J Z⟫ := by
  calc
    _ = ⟪J Y,J (J Z)⟫ := by rw [hj Z]
    _ = _ := J.inner_map_map _ _

theorem pairing (hj : Function.Involutive J) (Y Z : E) :
    ⟪response J Y,response J Z⟫ = 2 * ⟪response J Y,Z⟫ := by
  simp only [response,inner_add_left,inner_add_right,J.inner_map_map,symmetric J hj]
  ring

theorem gradient (hj : Function.Involutive J) (Y : E) :
    HasFDerivAt (energy J) (innerSL ℝ (response J Y)) Y := by
  refine WeightedDirection.derivative_of_support (G:=response J) ?_
    (continuous_id.add J.continuous).continuousAt
  intro x y
  have h := sq_nonneg ‖response J x-response J y‖
  rw [norm_sub_sq_real,pairing J hj] at h
  have he := pairing J hj x x
  rw [real_inner_self_eq_norm_sq] at he
  rw [inner_sub_right,energy,energy]
  linarith only [h,he]

theorem bound (Y : E) : ‖response J Y‖ ≤ 2 * ‖Y‖ := by
  rw [response,two_mul]
  exact (norm_add_le _ _).trans_eq (by rw [J.norm_map])

end

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {f : X → X} (hm : MeasurePreserving f μ μ)

def exchange : Lp E 2 μ →ₗᵢ[ℝ] Lp E 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ f hm

theorem exchange_ae (Y : Lp E 2 μ) : exchange hm Y =ᵐ[μ] Y ∘ f :=
  Lp.coeFn_compMeasurePreserving Y hm

theorem twice (hh : Function.Involutive f) :
    Function.Involutive (exchange (E:=E) hm) := by
  intro Y
  apply Lp.ext
  filter_upwards [exchange_ae hm (exchange hm Y),
    hm.quasiMeasurePreserving.ae (exchange_ae hm Y)] with x hx hy
  rw [hx,Function.comp_apply,hy,Function.comp_apply,hh x]

theorem paired_ae (Y : Lp E 2 μ) :
    response (exchange hm) Y =ᵐ[μ] fun x => Y x + Y (f x) := by
  filter_upwards [Lp.coeFn_add Y (exchange hm Y),exchange_ae hm Y] with x hx hy
  rw [response,hx,Pi.add_apply,hy,Function.comp_apply]

theorem paired_energy (Y : Lp E 2 μ) :
    energy (exchange hm) Y = (∫ x, ‖Y x + Y (f x)‖^2 ∂μ) / 4 := by
  rw [energy,← real_inner_self_eq_norm_sq,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [paired_ae hm Y] with x hx
  rw [real_inner_self_eq_norm_sq,hx]

#print axioms gradient
#print axioms twice
#print axioms paired_energy

end NonLocalLib.Kernel.InvolutionEnergy
