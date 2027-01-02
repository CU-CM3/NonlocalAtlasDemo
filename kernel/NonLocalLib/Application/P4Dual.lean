module

public import NonLocalLib.Kernel.DualWork
public import NonLocalLib.Application.P4Potential

/-!
# P4 — dual norms and stability

Use the signed quotients on the test spaces, excluding the zero denominator
as on page 204. In the free problem the balanced section represents the
quotient by rigid motions.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

open Kernel.DualWork

/-- Energy seminorm on L² representatives. -/
def size18 (w : V → V → ℝ) (κ η : V → ℝ) (v : Fields s) := norm18 s w κ η v

theorem size_even (H : Coefficients s w κ η) (hs : s.Nonempty) (v : Fields s) :
    size18 w κ η (-v) = size18 w κ η v := by
  simp only [size18,← work_root H hs,← bilinear_work H hs,map_neg,
    LinearMap.neg_apply,neg_neg]

theorem size_sq (H : Coefficients s w κ η) (hs : s.Nonempty) (u : Fields s) :
    size18 w κ η u ^ 2 = work18 w κ η u u := by
  rw [size18,← work_root H hs,Real.sq_sqrt (work_nonneg H hs u)]

theorem work_bound (H : Coefficients s w κ η) (hs : s.Nonempty) (u v : Fields s) :
    |work18 w κ η u v| ≤ size18 w κ η u * size18 w κ η v := by
  rw [size18,size18,← work_root H hs,← work_root H hs]
  exact Kernel.PositiveWork.schwarz (bilinear18 H hs) (work_symm w κ η)
    (work_nonneg H hs) u v

/-- For a homogeneous constraint the response has exactly the dual norm
of the load, including when the load is zero. -/
theorem dual_identity (H : Coefficients s w κ η) (hs : s.Nonempty)
    {W : Submodule ℝ (Fields s)} {F : Fields s → ℝ} {u : Fields s}
    (hu : u ∈ W) (sol : ∀ v ∈ W, work18 w κ η u v = F v) :
    dual W (size18 w κ η) F = size18 w κ η u := by
  apply sharp (show 0 ≤ size18 w κ η u from Real.sqrt_nonneg _) _ hu rfl
  · rw [← sol u hu,size_sq H hs]
  intro v hv
  rw [← sol v hv]
  exact work_bound H hs u v

/-- Absolute work is controlled by the supremum of signed quotients. -/
theorem dual_controls (H : Coefficients s w κ η) (hs : s.Nonempty)
    {W : Submodule ℝ (Fields s)} (F : Fields s →ₗ[ℝ] ℝ)
    (hc : ∃ c > 0, ∀ v ∈ W, c * ‖v‖ ≤ norm18 s w κ η v)
    (hf : BddAbove (ratios W (size18 w κ η) F)) :
    ∀ v ∈ W, |F v| ≤ dual W (size18 w κ η) F * norm18 s w κ η v :=
  controls hf (size_even H hs) (map_neg F) hc

/-- Arbitrary changes in body loads and prescribed traces. -/
theorem displacement_stability (H : Coefficients s w κ η) (hs : IsConnected s)
    {I : Set V} (hi : I ⊆ s) {F G : Fields s →ₗ[ℝ] ℝ} {u y : Fields s}
    (hu : ∀ v ∈ fixedSpace hi, work18 w κ η u v = F v)
    (hy : ∀ v ∈ fixedSpace hi, work18 w κ η y v = G v)
    {m : ℝ} (hm : 0 ≤ m)
    (bound : ∀ v ∈ fixedSpace hi, |F v - G v| ≤ m * norm18 s w κ η v) :
    norm18 s w κ η (u - y : Fields s) ≤ m + volumeTrace w κ η I (u - y) := by
  obtain ⟨B,eq⟩ := work_continuous H hs
  have root (v : Fields s) : Real.sqrt (B v v) = norm18 s w κ η v := by
    rw [eq,work_root H hs.nonempty]
  have symm (v z : Fields s) : B v z = B z v := by rw [eq,eq,work_symm w κ η v z]
  have pos (v : Fields s) : 0 ≤ B v v := by rw [eq]; exact work_nonneg H hs.nonempty v
  have hl : Kernel.PositiveWork.Load (fixedSpace hi) B (⇑(F - G)) m :=
    ⟨hm,fun v _ z _ => map_add (F - G) v z,fun t v _ => (F - G).map_smul t v,fun v hv => by
      rw [root]; exact bound v hv⟩
  have sol (v : Fields s) (hv : v ∈ fixedSpace hi) : B (u-y) v = (F - G) v := by
    rw [map_sub]
    change B u v - B y v = F v - G v
    rw [eq,eq,hu v hv,hy v hv]
  simpa only [root,same_data,volumeTrace] using
    Kernel.PositiveWork.trace_bound symm pos hl (u-y) (u-y) (by simp) sol

/-- Any two equilibria, even with different compatible loads and without
a common choice of rigid displacement. -/
theorem traction_stability (H : Coefficients s w κ η) (hs : IsConnected s)
    {F G : Fields s → ℝ} {u y : Fields s}
    (hu : ∀ v, work18 w κ η u v = F v) (hy : ∀ v, work18 w κ η y v = G v)
    {m : ℝ} (hm : 0 ≤ m)
    (bound : ∀ v, |F v - G v| ≤ m * norm18 s w κ η v) :
    norm18 s w κ η (u - y : Fields s) ≤ m := by
  apply free_estimate H hs (u:=u-y) hm
  rw [← bilinear_work H hs.nonempty,map_sub (bilinear18 H hs.nonempty),LinearMap.sub_apply,
    bilinear_work,bilinear_work,hu,hy]
  exact (le_abs_self _).trans (bound _)

#print axioms dual_identity
#print axioms dual_controls
#print axioms displacement_stability
#print axioms traction_stability

end NonLocalLib.Application.P4.Body
