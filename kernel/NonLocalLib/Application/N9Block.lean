module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N9 · A nonzero Fourier mode of the nonlocal Stokes equations

After absorbing i into the pressure amplitude, both occurrences of the
divergence symbol use the same real vector b. The pressure and velocity
may be complex. The constant mode is outside this calculation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N9Block

variable {D : Type*} [Fintype D]

def dot (x y : D → ℂ) := ∑ i, x i * y i

def solves (a : ℂ) (b f : D → ℂ) (y : (D → ℂ) × ℂ) : Prop :=
  (∀ i, a * y.1 i + b i * y.2 = f i) ∧ dot b y.1 = 0

-- claim: N9-result-1@2
/-- The finite-dimensional block in the abstract's solvability claim.
Assume a nonzero diffusion multiplier and nonvanishing squared divergence
symbol on this mode. These imply unique velocity and pressure for every
force. For the PDE one must establish the multipliers, norm bounds and
limit over all modes. -/
theorem invertible {a : ℂ} {b : D → ℂ} (ha : a ≠ 0) (hb : dot b b ≠ 0)
    (f : D → ℂ) : ∃! y, solves a b f y := by
  let q := dot b f / dot b b
  let u := fun i => (f i - b i * q) / a
  have hu (i : D) : a * u i + b i * q = f i := by
    unfold u
    field_simp
    ring
  have balance {v : D → ℂ} {p : ℂ} (he : ∀ i, a * v i + b i * p = f i) :
      a * dot b v + dot b b * p = dot b f := by
    unfold dot
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← he i]
    ring
  refine ⟨(u, q), ⟨hu, ?_⟩, ?_⟩
  · have hh := balance hu
    rw [show dot b b * q = dot b f by unfold q; field_simp] at hh
    exact (mul_eq_zero.mp (add_right_cancel (hh.trans (zero_add _).symm))).resolve_left ha
  · rintro ⟨v,p⟩ ⟨hv,hz⟩
    have h := balance hv
    rw [hz, mul_zero, zero_add] at h
    have hp : p = q := (eq_div_iff hb).mpr (by rw [mul_comm, h])
    refine Prod.ext ?_ hp
    funext i
    apply mul_left_cancel₀ ha
    exact add_right_cancel (show a * v i + b i * q = a * u i + b i * q by
      rw [hu, ← hp]; exact hv i)

#print axioms invertible

end NonLocalLib.Application.N9Block
