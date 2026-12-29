module
public import NonLocalLib.Kernel.ThinCharge
public import NonLocalLib.Kernel.ScaledCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An upper bound on the whole interaction from a thin inner layer
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

theorem Projection.layer_bound (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hn : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t)
    (hc : ConcaveOn ℝ (Ici 0) f)
    (hf : ContinuousOn f (Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    {B : ℝ} (hl : ThinLayer U B) (he : 0 < ε) :
    P.potential U C J f ε w ≤ P.insideCost (bondMeasure d C J) (direction q) U a b w +
      ENNReal.ofReal (C * K * b * B) * volume (ball (0:Body d) 1) := by
  obtain ⟨O,hO,h₀,hs⟩ := hl.2 ε he
  have hi : O ⊆ U := fun x hx => h₀ x hx (mem_closedBall_self he.le)
  have hx : U = O ∪ U \ O := by
    ext x
    simp only [Set.mem_union,Set.mem_sdiff]
    exact ⟨fun h => or_iff_not_imp_left.mpr fun h' => ⟨h,h'⟩,fun h => h.elim (fun hy => hi hy) (·.1)⟩
  refine le_trans (b := P.potential O C J f ε w + P.potential (U \ O) C J f ε w) ?_ ?_
  · unfold potential
    nth_rw 1 [hx]
    exact lintegral_union_le _ _ _
  exact add_le_add (P.core_upper hq hC hK hj hJ hc hf ha hr ht hU hb hw hu he hO h₀)
    (P.thin_upper hC hK hn hJ (extended hc hf ha hr ht) he hs)

#print axioms Projection.layer_bound

end NonLocalLib.Kernel.SliceLimit
