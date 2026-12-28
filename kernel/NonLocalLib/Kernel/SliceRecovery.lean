module

public import NonLocalLib.Kernel.SliceClearUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The two variational bounds coincide on fields supported away from the boundary -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ} {e : ι → Body d} {r : ι → ℝ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {K C : ℝ}

variable {J : ℝ → ℝ} {ε M : ℝ} {q : Body d} {δ : ℕ → ℝ}
variable [BorelSpace V] [SecondCountableTopology V]
variable (P : Projection (Body d) V)

theorem Projection.fixed_interior (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (hM : 0 ≤ M) (hwM : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M)
    {S : Set (Body d)} (hS : IsCompact S) (hi : S ⊆ U) (hz : ∀ x ∉ S, w x = 0) :
    Tendsto (fun n => P.potential U C J f (δ n) w) atTop
      (𝓝 (P.insideCost (bondMeasure d C J) (direction q) U a b w)) := by
  obtain ⟨ρ,hρ,h₀⟩ := clearance_of_compact hU hS hi hz
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · exact P.physical_lower (z := fun _ => w) hq hC hK hj hJ hc hf ha hr ht hU hb hd hdl
      hw (fun _ => hw) hu (by simp) hM (fun _ => hwM)
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hdl.eventually (gt_mem_nhds hρ)] with n h
  exact P.clear_upper hq hC hK hj hJ hc hf ha hr ht hU hb hw hu h₀ (hd n) h

theorem Projection.constant_recovery (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (hM : 0 ≤ M) (hwM : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M)
    {S : Set (Body d)} (hS : IsCompact S) (hi : S ⊆ U) (hz : ∀ x ∉ S, w x = 0)
    {z : ℕ → Body d → V} (hm : ∀ n, Measurable (z n))
    (hm' : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0)) :
    limsup (fun n => P.potential U C J f (δ n) w) atTop ≤
      liminf (fun n => P.potential U C J f (δ n) (z n)) atTop := by
  rw [(P.fixed_interior hq hC hK hj hJ hc hf ha hr ht hU hb hd hdl hw hu hM hwM hS hi hz).limsup_eq]
  exact P.physical_lower hq hC hK hj hJ hc hf ha hr ht hU hb hd hdl hw hm hu hv hM hm'

#print axioms Projection.fixed_interior
#print axioms Projection.constant_recovery
end NonLocalLib.Kernel.SliceLimit
