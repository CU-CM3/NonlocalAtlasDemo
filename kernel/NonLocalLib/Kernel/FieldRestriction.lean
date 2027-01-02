module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Vector-valued volume data on a smaller measure

A measure domination gives a bounded L² restriction, with no need for
a pointwise trace on equivalence classes. Its kernel is complete.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.FieldRestriction

open MeasureTheory

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure X}

/-- Read a field on the smaller measure. -/
def restrict (h : ν ≤ μ) : Lp E 2 μ →L[ℝ] Lp E 2 ν := by
  let F := fun u : Lp E 2 μ => ((Lp.memLp u).mono_measure h).toLp u
  have coe (u : Lp E 2 μ) : F u =ᵐ[ν] (u : X → E) := MemLp.coeFn_toLp _
  let A : Lp E 2 μ →ₗ[ℝ] Lp E 2 ν := {
    toFun := F
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [coe (u + v), (Lp.coeFn_add u v).filter_mono (ae_mono h),
        Lp.coeFn_add (F u) (F v), coe u, coe v] with x h₁ h₂ h₃ h₄ h₅
      simp only [h₁, h₂, h₃, Pi.add_apply, h₄, h₅]
    map_smul' := by
      intro t u
      change F (t • u) = t • F u
      apply Lp.ext
      filter_upwards [coe (t • u), (Lp.coeFn_smul t u).filter_mono (ae_mono h),
        Lp.coeFn_smul t (F u), coe u] with x h₁ h₂ h₃ h₄
      simp only [h₁, h₂, h₃, Pi.smul_apply, h₄] }
  refine A.mkContinuous 1 (fun u => ?_)
  change ‖F u‖ ≤ 1 * ‖u‖
  rw [one_mul, Lp.norm_def u]
  unfold F
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top (eLpNorm_mono_measure u h)

theorem restrict_coe (h : ν ≤ μ) (u : Lp E 2 μ) :
    restrict h u =ᵐ[ν] (u : X → E) :=
  MemLp.coeFn_toLp ((Lp.memLp u).mono_measure h)

theorem restrict_eq (h : ν ≤ μ) (u v : Lp E 2 μ) :
    restrict h u = restrict h v ↔ (u : X → E) =ᵐ[ν] (v : X → E) := by
  rw [Lp.ext_iff]
  exact ⟨fun H => (restrict_coe h u).symm.trans (H.trans (restrict_coe h v)),
    fun H => (restrict_coe h u).trans (H.trans (restrict_coe h v).symm)⟩

theorem restrict_zero (h : ν ≤ μ) (u : Lp E 2 μ) :
    restrict h u = 0 ↔ (u : X → E) =ᵐ[ν] 0 := by
  rw [Lp.ext_iff]
  have z := Lp.coeFn_zero E 2 ν
  exact ⟨fun H => (restrict_coe h u).symm.trans (H.trans z),
    fun H => (restrict_coe h u).trans (H.trans z.symm)⟩

/-- Closed homogeneous test space, also for vector-valued volume data. -/
def fixed (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (h : ν ≤ μ) :
    Submodule ℝ (Lp E 2 μ) :=
  (restrict (E:=E) h).toLinearMap.ker

theorem complete_fixed [CompleteSpace E] (h : ν ≤ μ) : CompleteSpace (fixed E h) :=
  IsClosed.completeSpace_coe (hs := (restrict (E:=E) h).isClosed_ker)

theorem prescribed (h : ν ≤ μ) (u v : Lp E 2 μ) :
    u - v ∈ fixed E h ↔ (u : X → E) =ᵐ[ν] (v : X → E) := by
  change restrict h (u - v) = 0 ↔ _
  rw [map_sub, sub_eq_zero, restrict_eq]

end NonLocalLib.Kernel.FieldRestriction
