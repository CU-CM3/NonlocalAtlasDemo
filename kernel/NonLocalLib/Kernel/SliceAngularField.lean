module

public import NonLocalLib.Kernel.SliceAngular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The projected L² pairing with the actual weighted bond measure -/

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

theorem bond_angular_product [NeZero d] (hj : Measurable J) (hK : 0 ≤ K)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K) {q : Body d} (hq : ‖q‖ = 1)
    (x y : Body d) :
    (∫ ξ, ⟪x,direction q ξ⟫ * ⟪y,direction q ξ⟫ ∂bondMeasure d 1 J) =
      volume.real (ball (0:Body d) 1) * radialMass d J * ⟪x,y⟫ := by
  have hk (r : ℝ) (hr : r ∈ Ico (0:ℝ) 1) : |J r| ≤ K := by
    rw [abs_of_nonneg (hJ r hr).1]
    exact (hJ r hr).2
  rw [bondMeasure,integral_withDensity_eq_integral_toReal_smul (weight_meas _ hj)
    (Eventually.of_forall fun ξ => ENNReal.ofReal_lt_top),← angular_product hj hK hk hq]
  apply setIntegral_congr_fun measurableSet_ball
  intro ξ hξ
  rw [mem_ball,dist_zero_right] at hξ
  simp only [weight,one_mul,ENNReal.toReal_ofReal (mul_nonneg (hJ _ ⟨norm_nonneg _,hξ⟩).1
    (norm_nonneg _)),smul_eq_mul]

variable {X : Type*} [MeasurableSpace X] {σ : Measure X} [SFinite σ]

theorem bond_field_product [NeZero d] (hj : Measurable J) (hK : 0 ≤ K)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K) {q : Body d} (hq : ‖q‖ = 1)
    (G H : X → Body d) (v w : Lp ℝ 2 (σ.prod (bondMeasure d 1 J)))
    (hv : ∀ᵐ p ∂σ.prod (bondMeasure d 1 J), v p = ⟪G p.1,direction q p.2⟫)
    (hw : ∀ᵐ p ∂σ.prod (bondMeasure d 1 J), w p = ⟪H p.1,direction q p.2⟫) :
    ⟪v,w⟫ = volume.real (ball (0:Body d) 1) * radialMass d J * ∫ x, ⟪G x,H x⟫ ∂σ := by
  have := weight_finite d (by norm_num : (0:ℝ) ≤ 1) hK (fun r hr => (hJ r hr).2)
  let F := fun p : X × Body d => ⟪G p.1,direction q p.2⟫ * ⟪H p.1,direction q p.2⟫
  have he : (fun p => ⟪v p,w p⟫) =ᵐ[σ.prod (bondMeasure d 1 J)] F := by
    filter_upwards [hv,hw] with p hp ht
    simp only [F,hp,ht,Real.inner_apply]
  have hi : Integrable F (σ.prod (bondMeasure d 1 J)) := (L2.integrable_inner v w).congr he
  rw [L2.inner_def,integral_congr_ae he,integral_prod _ hi,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => bond_angular_product hj hK hJ hq (G x) (H x))

#print axioms bond_angular_product
#print axioms bond_field_product
end NonLocalLib.Kernel.SliceLimit
