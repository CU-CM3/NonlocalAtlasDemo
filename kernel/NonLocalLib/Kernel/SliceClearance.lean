module

public import NonLocalLib.Kernel.SliceUpperSupport
public import NonLocalLib.Kernel.SlicePhysicalBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Interior support eliminates every short exit contribution -/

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


def Clearance (U : Set (Body d)) (w : Body d → V) (ρ : ℝ) :=
  ∀ x, w x ≠ 0 → ball x ρ ⊆ U

omit [MeasurableSpace V] in
theorem clearance_of_compact (hU : IsOpen U) {S : Set (Body d)} (hk : IsCompact S)
    (hs : S ⊆ U) (hw : ∀ x ∉ S, w x = 0) : ∃ ρ > 0, Clearance U w ρ := by
  obtain ⟨r,hr,O,hO,hsub⟩ := hk.exists_thickening_image_subset (f := id) hU
    (fun _ _ => continuousAt_id) hs
  rw [image_id] at hsub
  refine ⟨r,hr,?_⟩
  intro x hx y hy
  have hx' : x ∈ S := by_contra fun hn => hx (hw x hn)
  exact hsub (mem_thickening_iff.mpr ⟨x,subset_of_mem_nhdsSet hO hx',mem_ball.mp hy⟩)

theorem projection_interval (P : Projection ι V) (he : ∀ i, ‖e i‖ = 1)
    (p : ι × Body d) {ρ : ℝ} (h₀ : Clearance U w ρ) (hr : h < ρ) :
    P.sectionAt e w p (x+h) = P.sectionAt e w p x ∨ Icc x (x+h) ⊆ windowSet U e p := by
  by_cases hz : w (point e p x) = 0 ∧ w (point e p (x+h)) = 0
  · left
    simp [Projection.sectionAt,hz.1,hz.2]
  right
  intro t ht
  have dist_eq (s : ℝ) : dist (point e p t) (point e p s) = |t-s| := by
    rw [dist_eq_norm,point,point,add_sub_add_left_eq_sub,← sub_smul,norm_smul,he,
      mul_one,Real.norm_eq_abs]
  by_cases hx : w (point e p x) = 0
  · apply h₀ _ (show w (point e p (x+h)) ≠ 0 from fun h => hz ⟨hx,h⟩)
    rw [mem_ball,dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2]
  apply h₀ _ hx
  rw [mem_ball,dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2]

theorem Projection.interior_full (P : Projection (Body d) V) (μ : Measure (Body d))
    (e : Body d → Body d) (hU : IsOpen U) {S : Set (Body d)} (hk : IsClosed S)
    (hs : S ⊆ U) (hw : ∀ x ∉ S, w x = 0)
    (hf : ∀ᵐ p ∂lineMeasure μ e, FiniteSBV univ (P.sectionAt e w p)) (a b : ℝ) :
    P.insideCost μ e U a b w = P.fullCost μ e a b w := by
  apply lintegral_congr_ae
  filter_upwards [hf] with p hp
  obtain ⟨_,R,_⟩ := hp
  have ht : IsClosed (windowSet S e p) := hk.preimage
    (show Continuous (point e p) by unfold point; fun_prop)
  refine (support_cost (window_open hU _ _) ht (preimage_mono hs) ?_ R a b).symm
  intro t h
  unfold Projection.sectionAt
  rw [hw _ h,P.zero]

#print axioms clearance_of_compact
#print axioms projection_interval
#print axioms Projection.interior_full
end NonLocalLib.Kernel.SliceLimit
