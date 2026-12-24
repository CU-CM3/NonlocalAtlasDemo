module

public import NonLocalLib.Kernel.Frequency
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section

open Set MeasureTheory NonLocalLib.Kernel.Frequency
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.F2

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- The angular measure can carry the weight on the unit half sphere. -/
def pairing (u v : Lp ℝ 2 μ) : ℝ := ∫ θ, u θ * v θ ∂μ

theorem pairing_inner (u v : Lp ℝ 2 μ) : pairing u v = ⟪u, v⟫ := by
  simp [pairing, MeasureTheory.L2.inner_def, mul_comm]

theorem pairing_self (u : Lp ℝ 2 μ) : pairing u u = ‖u‖ ^ 2 := by
  rw [pairing_inner, real_inner_self_eq_norm_sq]

-- claim: F2-t6-1@1
/-- Theorem 6.1, radial part. From the weighted surface integrals, the bulk-to-surface
identity (6.3) and the radial derivatives in (6.2) and (6.4), prove monotonicity and
characterize every constant frequency by homogeneity in angular L². The profiles
include the surface factor of degree d/2 with d = n + a. Assume positive surface mass
and strong trace differentiability. Deriving these hypotheses from the PDE and the
mixed condition on the flat boundary remains open here. -/
theorem weightedFrequency {R d : ℝ} {H D : ℝ → ℝ} {U V : ℝ → Lp ℝ 2 μ}
    (pos : ∀ r ∈ Ioo 0 R, 0 < H r)
    (mass : ∀ r ∈ Ioo 0 R, H r = pairing (U r) (U r))
    (flux : ∀ r ∈ Ioo 0 R, D r = pairing (U r) (V r))
    (hder : ∀ r ∈ Ioo 0 R, HasDerivAt H (d / r * H r + 2 * D r) r)
    (dder : ∀ r ∈ Ioo 0 R, HasDerivAt D ((d - 1) / r * D r + 2 * pairing (V r) (V r)) r)
    (uder : ∀ r ∈ Ioo 0 R, HasDerivAt U (V r + (d / (2 * r)) • U r) r) :
    MonotoneOn (ratio H D) (Ioo 0 R) ∧
      ∀ c : ℝ, EqOn (ratio H D) (fun _ => c) (Ioo 0 R) ↔
        ∀ x ∈ Ioo 0 R, ∀ y ∈ Ioo 0 R,
          y ^ (-(c + d / 2)) • U y = x ^ (-(c + d / 2)) • U x := by
  have h (r : ℝ) (hr : r ∈ Ioo 0 R) : RadialAt d H D 0 U V r := by
    refine ⟨hr.1, pos r hr, (mass r hr).trans (pairing_self _),
      (flux r hr).trans (pairing_inner _ _), hder r hr, ?_⟩
    simpa [pairing_self] using dder r hr
  exact ⟨monotone h, fun _ => constant_iff_homogeneous h uder⟩

#print axioms weightedFrequency

end NonLocalLib.Application.F2
