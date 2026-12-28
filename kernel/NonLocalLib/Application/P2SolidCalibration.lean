module

public import NonLocalLib.Application.P2SolidLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · Calibrating the shear response

Silling et al., J. Elasticity 88 (2007), pp. 174–175, (106)–(113).
The limiting comparison is required for every symmetric trace-free
homogeneous strain. A nonzero shear for the converse is constructed
in the proof. No constitutive or quadrature condition is added.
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


def pureShear (L : Vec3 →L[ℝ] Vec3) :=
  (∀ i j, coeff L i j = coeff L j i) ∧ ∑ i, coeff L i i = 0

theorem test_shear : ∃ L, pureShear L ∧ 0 < shearNorm (coeff L) := by
  have h : finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  let i : Fin (finrank ℝ Vec3) := ⟨0,by omega⟩
  let j : Fin (finrank ℝ Vec3) := ⟨1,by omega⟩
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; simp [i,j] at this
  let L := (innerSL ℝ (β₃ i)).smulRight (β₃ j) + (innerSL ℝ (β₃ j)).smulRight (β₃ i)
  have eq (a b) : coeff L a b =
      ((if i = a then 1 else 0) * (if j = b then 1 else 0) +
       (if j = a then 1 else 0) * (if i = b then 1 else 0) : ℝ) := by
    change ⟪⟪β₃ i, β₃ a⟫ • β₃ j + ⟪β₃ j, β₃ a⟫ • β₃ i, β₃ b⟫ = _
    simp only [inner_add_left,real_inner_smul_left,orthonormal_iff_ite.mp (β₃).orthonormal]
  refine ⟨L,⟨?_,?_⟩,?_⟩
  · intro a b
    rw [eq,eq]
    ring
  · apply Finset.sum_eq_zero
    intro a _
    by_cases ha : i = a
    · simp [eq,← ha,hij.symm]
    · simp [eq,ha]
  · unfold shearNorm
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨i,Finset.mem_univ _,?_⟩
    apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
    exact ⟨j,Finset.mem_univ _,by simp [eq,hij]⟩

-- claim: P2-result-7@1
/-- The real-valued energy is defined on all homogeneous deformations.
Its quadratic limit agrees with the classical shear energy on every
trace-free symmetric strain precisely for the coefficient (112). -/
theorem shear_calibration (h : Influence δ w) (k α μ : ℝ) :
    (∀ L, ∀ t, Admissible δ w (motion L t)) ∧
    ((∀ L, pureShear L →
      Tendsto (fun t => energy δ k α w (motion L t) / t^2) (𝓝[≠] 0)
        (𝓝 (μ * shearNorm (coeff L)))) ↔ α = 15 * μ / mass δ w) := by
  refine ⟨fun L t => motion_admissible L t h,?_⟩
  have hp := h.pos
  constructor
  · intro he
    obtain ⟨L,hL,hn⟩ := test_shear
    have eq := tendsto_nhds_unique (shear_limit L h k α hL.1 hL.2) (he L hL)
    rw [mul_left_inj' hn.ne'] at eq
    rw [eq_div_iff hp.ne']
    linarith
  · intro he L hL
    have eq := shear_limit L h k α hL.1 hL.2
    rw [he]
    rwa [he,show 15 * μ / mass δ w * mass δ w / 15 = μ by field_simp] at eq

#print axioms shear_calibration

end NonLocalLib.Application.P2.Solid
