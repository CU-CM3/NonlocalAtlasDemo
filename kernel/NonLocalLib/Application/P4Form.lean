module

public import NonLocalLib.Application.P4Readings
public import NonLocalLib.Kernel.PositiveWork

/-!
# P4 · The physical bilinear form on the full body

Equation (18) on page 201, with the original measurable coefficients.
The sign argument uses the two terms together. Neither positivity of
the dilatation coefficient nor strict positivity on all L² is assumed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

/-- Work of u against v, including both tensor traces of (18). -/
def work18 (w : V → V → ℝ) (κ η : V → ℝ) (u v : Fields s) :=
  (∫ z, η z.1 * w z.1 z.2 * (bondTrace u z * bondTrace v z) ∂(dom s).prod (dom s)) +
    ∫ x in s, sigma s w κ η x * (meanTrace w u x * meanTrace w v x)

/-- Each term of the physical work is separately integrable. -/
theorem work_finite (H : Coefficients s w κ η) (hs : s.Nonempty) (u v : Fields s) :
    Integrable (fun z : V × V => η z.1 * w z.1 z.2 * (bondTrace u z * bondTrace v z))
      ((dom s).prod (dom s)) ∧
    Integrable (fun x => sigma s w κ η x * (meanTrace w u x * meanTrace w v x)) (dom s) :=
  ⟨(pair_readings H).integrable u v, (local_readings H hs).integrable u v⟩

/-- Algebraic form before proving continuity. -/
def bilinear18 (H : Coefficients s w κ η) (hs : s.Nonempty) :
    Fields s →ₗ[ℝ] Fields s →ₗ[ℝ] ℝ :=
  (pair_readings H).form + (local_readings H hs).form

theorem bilinear_work (H : Coefficients s w κ η) (hs : s.Nonempty) (u v : Fields s) :
    bilinear18 H hs u v = work18 w κ η u v := rfl

theorem work_symm (w : V → V → ℝ) (κ η : V → ℝ) (u v : Fields s) :
    work18 w κ η u v = work18 w κ η v u := by
  simp only [work18, mul_comm (bondTrace u _) (bondTrace v _),
    mul_comm (meanTrace w u _) (meanTrace w v _)]

theorem work_self (H : Coefficients s w κ η) (hs : s.Nonempty) (u : Fields s) :
    work18 w κ η u u = energy s (cut s w) κ η u := by
  have := H.rows.finite
  have h := (physical_iff H hs _).mpr (Lp.memLp u)
  have hrow : Integrable (pairRow s w η u) (dom s) := h.pair.integral_prod_left
  have hw : work18 w κ η u u =
      (∫ z, elasticPair w η u z ∂(dom s).prod (dom s)) + ∫ x in s, localTerm s w κ η u x := by
    simp only [work18, bondTrace, meanTrace, elasticPair, localTerm, sq, mul_assoc]
  rw [hw, integral_prod _ h.pair, energy,
    integral_congr_ae (cut_density H.rows.opened.measurableSet u κ η),
    integral_congr_ae (density_eq H (Lp.memLp u))]
  simp only [Pi.add_apply]
  rw [integral_add hrow h.localPart]
  rfl

theorem work_nonneg (H : Coefficients s w κ η) (hs : s.Nonempty) (u : Fields s) :
    0 ≤ work18 w κ η u u := by
  rw [work_self H hs]
  exact energy_nonneg H.extend hs ((energy_iff H.extend hs _).mpr (Lp.memLp u))

theorem work_root (H : Coefficients s w κ η) (hs : s.Nonempty) (u : Fields s) :
    Real.sqrt (work18 w κ η u u) = norm18 s w κ η u := by
  rw [work_self H hs, norm18_cut H hs (Lp.memLp u)]
  rfl

theorem field_size (u : Fields s) : L2size s u = ‖u‖ := by
  rw [norm_L2 (Lp.memLp u), Lp.toLp_coeFn]

theorem work_upper (H : Coefficients s w κ η) (hs : IsConnected s) :
    ∃ C > 0, ∀ u : Fields s, Real.sqrt (work18 w κ η u u) ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := body_upper H hs
  refine ⟨C, hC, fun u => ?_⟩
  rw [work_root H hs.nonempty, ← field_size u]
  exact (h u (Lp.memLp u)).1

/-- Realize the full physical form on the complete ambient L² space. -/
theorem work_continuous (H : Coefficients s w κ η) (hs : IsConnected s) :
    ∃ B : Fields s →L[ℝ] Fields s →L[ℝ] ℝ, ∀ u v, B u v = work18 w κ η u v := by
  obtain ⟨C, _, h⟩ := work_upper H hs
  exact Kernel.PositiveWork.continuous_realization (bilinear18 H hs.nonempty)
    (work_symm w κ η) (work_nonneg H hs.nonempty) C h

theorem work_null (H : Coefficients s w κ η) (hs : IsConnected s)
    (z : Fields s) (hz : norm18 s w κ η z = 0) (u : Fields s) :
    work18 w κ η u z = 0 := by
  rw [← work_root H hs.nonempty z, Real.sqrt_eq_zero (work_nonneg H hs.nonempty z)] at hz
  exact Kernel.PositiveWork.null_pair (bilinear18 H hs.nonempty)
    (work_symm w κ η) (work_nonneg H hs.nonempty) hz u

#print axioms work_finite
#print axioms work_self
#print axioms work_nonneg
#print axioms work_continuous
#print axioms work_null

end NonLocalLib.Application.P4.Body
