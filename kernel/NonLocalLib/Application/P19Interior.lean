module

public import NonLocalLib.Kernel.SliceRecovery
public import NonLocalLib.Application.P19Slicing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Interior longitudinal energies in Theorems 6.5 and 7.1 -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Slicing
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.SliceLimit

open scoped ENNReal

variable {d : ℕ} {U : Set (Body d)} {q : Body d}
variable {f J : ℝ → ℝ} {a b M K : ℝ} {δ : ℕ → ℝ} {w : Body d → Body d}

-- claim: P19-t6-5@1
/-- Theorem 6.5, (6.33). For a fixed field supported on a compact
subset of the body, identify the limit of the original double
integral with the weighted cost of its one-dimensional sections.
No SBV assumption on the sections is required. Relating this
quantity to LEFM and treating nonzero boundary traces are separate. -/
theorem interior_limit (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (hM : 0 ≤ M) (hwM : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M)
    {S : Set (Body d)} (hS : IsCompact S) (hi : S ⊆ U) (hz : ∀ x ∉ S, w x = 0) :
    Tendsto (fun n => (longitudinal hq).potential U (normalization d) J f (δ n) w)
      atTop (𝓝 ((longitudinal hq).insideCost (bondMeasure d (normalization d) J)
        (direction q) U a b w)) :=
  (longitudinal hq).fixed_interior hq (normalization_nonneg d) hK hj hJ hc hf ha hr ht hU
    hb hd hdl hw hu hM hwM hS hi hz

-- claim: P19-t7-1@1
/-- Theorem 7.1. At any target supported on a compact subset of
the body the constant sequence attains an upper limit no larger
than the lower limit of any admissible sequence of the same bound
converging to that target in L². The approximants need no interior
support condition. The full geometric formula and general boundary
behavior remain open in this argument. -/
theorem interior_recovery (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (hM : 0 ≤ M) (hwM : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M)
    {S : Set (Body d)} (hS : IsCompact S) (hi : S ⊆ U) (hz : ∀ x ∉ S, w x = 0)
    {z : ℕ → Body d → Body d} (hm : ∀ n, Measurable (z n))
    (hm' : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0)) :
    limsup (fun n => (longitudinal hq).potential U (normalization d) J f (δ n) w) atTop ≤
      liminf (fun n => (longitudinal hq).potential U (normalization d) J f (δ n) (z n)) atTop :=
  (longitudinal hq).constant_recovery hq (normalization_nonneg d) hK hj hJ hc hf ha hr ht
    hU hb hd hdl hw hu hM hwM hS hi hz hm hm' hv

#print axioms interior_limit
#print axioms interior_recovery
end NonLocalLib.Application.P19Slicing
