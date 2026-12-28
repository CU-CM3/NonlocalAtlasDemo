module

public import NonLocalLib.Application.P2SolidRadial
public import NonLocalLib.Kernel.AngularAverage
public import NonLocalLib.Kernel.BallProfile
public import NonLocalLib.Application.N2ElasticMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · From radial weights to the actual strain moments

The reference ball may have any positive radius. The angular averages
computed for N2 are unchanged by radial reweighting after normalization.
No fourth moment identity is required as an input.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Solid
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy
open scoped RealInnerProductSpace

variable {δ k α μ : ℝ} {w : ℝ → ℝ} {Y : Vec3 → Vec3}

open NonLocalLib.Application.N2.Elastic
open NonLocalLib.Kernel.RadialDerivative
open Module

local notation "β₃" => stdOrthonormalBasis ℝ Vec3
local notation "p₃" => BallProfile.normalized Vec3 (δ := 1) zero_lt_one le_rfl
local notation "ν₃" => momentLaw Vec3 (BallProfile.profile Vec3 1)


theorem reweight (δ : ℝ) (w : ℝ → ℝ) (g : Vec3 → ℝ)
    (hg : ∀ r : ℝ, 0 < r → ∀ z, g (r • z) = g z) :
    (∫ z, w ‖z‖ * ‖z‖ ^ 2 * g z ∂bonds δ) =
      mass δ w / 3 * ∫ z, g z ∂ν₃ := by
  let v := fun r : ℝ => if r < δ then w r * r^2 else 0
  have eq (a : Vec3 → ℝ) : (∫ z, v ‖z‖ * a z) =
      ∫ z, w ‖z‖ * ‖z‖ ^ 2 * a z ∂bonds δ := by
    rw [bonds, ← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with z
    simp [v,Set.indicator,Metric.mem_ball,ite_mul]
  have em : (∫ z : Vec3, v ‖z‖) = mass δ w := by
    simpa only [mass,mul_one] using eq (fun _ => 1)
  have h := NonLocalLib.Kernel.Angular.radial_ratio (volume : Measure Vec3)
    v (fun r => BallProfile.profile Vec3 1 r * r ^ 2) g hg
  have norm := (p₃).normalized
  have dim : finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  rw [eq, em, norm, dim, ← law_integral p₃] at h
  push_cast at h
  linarith only [h]

def coeff (L : Vec3 →L[ℝ] Vec3) : Mat Vec3 := fun i j => ⟪L (β₃ i), β₃ j⟫

theorem linear_stretch (L : Vec3 →L[ℝ] Vec3) (z : Vec3) :
    ⟪L z,z⟫ / ‖z‖^2 = stretch (coeff L) z := by
  have eq : ⟪L z,z⟫ = ∑ i, ∑ j, coeff L i j * (⟪β₃ i,z⟫ * ⟪β₃ j,z⟫) := by
    conv_lhs => rw [← (β₃).sum_repr' z]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, coeff]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq]
  simp only [stretch, probe, Finset.sum_div, mul_div_assoc]

def shearNorm (A : Mat Vec3) := ∑ i, ∑ j, A i j ^ 2

theorem shear_second (A : Mat Vec3) (hs : ∀ i j, A i j = A j i)
    (ht : ∑ i, A i i = 0) :
    (∫ z, (stretch A z) ^ 2 ∂ν₃) = (2 / 5) * shearNorm A := by
  have h := navier_eq p₃ 0 1 A A
  have dim : finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  rw [stretch_average p₃,ht, mul_zero,zero_add,one_mul] at h
  simp only [sq, ← h]
  unfold navier shearNorm
  simp only [ht,mul_zero,zero_mul,add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i,show (finrank ℝ Vec3 : ℝ) = 3 by exact_mod_cast dim]
  ring

#print axioms reweight
#print axioms shear_second

end NonLocalLib.Application.P2.Solid
