module

public import NonLocalLib.Application.G8BarrierDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform comparison from sampled degrees and a fixed trial field
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids
variable {E ι : Type*} [MetricSpace E] [Fintype ι]
    {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {u : E → ℝ} {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞}
    {M ζ : ℝ≥0∞} {x y : E}

variable {D : Set E} {v γ : E → ℝ} {C : ℝ≥0∞} {K a A : ℝ}

theorem sparse_bound (h : Trial L g v w r C K)
    (hη : Profile η) (hr : 0 < r) (hn : 0 < n)
    (ht : sparse z n d r A) :
    graph z L n d η r w v ≤ edgeCost η C K * ENNReal.ofReal (1 + level A d) := by
  rw [graph, ENNReal.div_le_iff (by positivity) (by finiteness),total,Fintype.sum_sum_type]
  have hz (i : ι) : (∑ j : Fin n ⊕ ι, bond η r w v (node z L n (Sum.inr i))
      (node z L n j)) = 0 := Finset.sum_eq_zero fun _ _ => h.from_site hη hr _ _
  simp_rw [hz]
  rw [Finset.sum_const_zero,add_zero]
  let J := edgeCost η C K * ENNReal.ofReal r ^ 2 *
    ((n:ℝ≥0∞) * (ENNReal.ofReal (1 + level A d) * ENNReal.ofReal r ^ d))
  apply le_trans (b := ∑ _i : Fin n, J)
  · apply Finset.sum_le_sum
    intro i _
    exact (h.row hη hr _ n z).trans
      (mul_le_mul_of_nonneg_left (ht i i.isLt) zero_le)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add,
    show (n:ℝ≥0∞)^2 = n*n from sq _]
  unfold J
  exact le_of_eq (by ac_rfl)

theorem make_trial [ProperSpace E] (h : Buffer D L a) (g : ι → ℝ)
    (hg : ContinuousOn γ (D \ range L)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (r : ℝ), 2*r ≤ a/2 → ∀ ζ,
      Trial L g (field L g a) (capped L γ ζ) r C (lip g a) := by
  obtain ⟨B,hB⟩ := (shell_compact L a).exists_bound_of_continuousOn (hg.mono h.location)
  refine ⟨ENNReal.ofReal B,ENNReal.ofReal_ne_top,?_⟩
  intro r hr ζ
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,extension_bound L g a,
    fun i _ hi => h.on g i (hi.trans (by linarith only [hr,h.pos])),?_⟩
  intro x y hd hd'
  have hs := h.where_changes g (hd.trans hr) hd'
  have hx := hB x hs
  rw [Real.norm_eq_abs] at hx
  exact (capped_le γ ζ x (h.location hs)).trans
    (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hx))

end NonLocalLib.Application.G8.Barrier
