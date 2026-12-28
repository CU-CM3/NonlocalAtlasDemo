module

public import NonLocalLib.Kernel.SlicePhysical
public import NonLocalLib.Kernel.SliceProjectionLp
public import NonLocalLib.Kernel.SliceProjectionBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A joint slice lower bound from the ambient energy and strong convergence alone -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {e : ι → Body d} {r : ι → ℝ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w v₀ : Body d → V} {z : ℕ → Body d → V}

variable (P : Projection ι V)
variable {δ : ℕ → ℝ} [IsFiniteMeasure μ]

/-- The right-hand side is the original integral over positions
and bonds. No convergence or uniform energy on individual lines,
nor a preselected subsequence for the lower limit, is required. -/
theorem Projection.integral_lower (H : Potential f a b) (he : Measurable e)
    (h : ∀ i, ‖e i‖ = 1) (hr : Measurable r) (hpos : ∀ i, 0 < r i)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hm : ∀ n, AEStronglyMeasurable (z n - w) (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hL : liminf (fun n => P.energy μ U e (fun i => δ n*r i) f (z n)) atTop < ∞) :
    (∀ᵐ p ∂lineMeasure μ e, FiniteSBV (windowSet U e p) (P.sectionAt e w p) ∧
      MemLp (P.sectionAt e w p) ∞ (volume.restrict (windowSet U e p))) ∧
    UpperBound (lineMeasure μ e) (fun p => griffith (windowSet U e p) a b (P.sectionAt e w p))
      (liminf (fun n => P.energy μ U e (fun i => δ n*r i) f (z n)) atTop) := by
  let s := fun (p : ι × Body d) (n : ℕ) => δ n*r p.1
  let E := sliceEnergy (windowSet U e) f s (P.sequenceAt e z)
  have h₀ (n : ℕ) : Measurable (P.bond e (fun i => δ n*r i) f (z n)) :=
    P.meas_bond H he ((measurable_const (a := δ n)).mul hr) (hz n)
  have h₁ (n : ℕ) : E n = sectionSum U e (P.bond e (fun i => δ n*r i) f (z n)) :=
    funext fun p => P.split_bond H hb h (fun i => mul_pos (hd n) (hpos i)) (hz n) p
  have h₂ (n : ℕ) : Measurable (E n) := by
    rw [h₁]
    exact SliceLimit.section_meas he hU (h₀ n)
  have h₃ (n : ℕ) : P.energy μ U e (fun i => δ n*r i) f (z n) =
      ∫⁻ p, E n p ∂lineMeasure μ e := by
    rw [h₁,section_change he h hU (h₀ n)]
    rfl
  have h₄ (n : ℕ) : Measurable (sliceError (windowSet U e) (P.sequenceAt e z)
      (P.sectionAt e w) n) :=
    SliceLimit.section_meas he hU (P.mismatch_meas (hz n) hw)
  simp_rw [h₃] at hL ⊢
  refine family_lower H (window_open hU e) (window_finite hb h)
    (fun p n => mul_pos (hd n) (hpos p.1)) ?_
    (fun p n => P.section_meas e (hz n) p) (P.limit_mem he h hU hw hu)
    hM ?_ h₄ h₂ (P.limit_error he h hU hw hz hm hv) hL
  · intro p
    simpa only [zero_mul] using ht.mul_const (r p.1)
  · exact ae_all_iff.mpr fun n => P.section_infty he h hU (hz n) (hzM n)

#print axioms Projection.integral_lower
end NonLocalLib.Kernel.SliceLimit
