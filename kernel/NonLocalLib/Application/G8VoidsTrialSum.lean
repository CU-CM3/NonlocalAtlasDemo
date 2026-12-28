module

public import NonLocalLib.Application.G8VoidsEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the graph energy of a flat comparison field
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {μ : Measure E} {T : E → E} {u : E → ℝ}
    {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞} {M ζ : ℝ≥0∞} {x : E}

variable {D : Set E} {ρ : E → ℝ≥0∞} {ν : Measure E}
    {e : ℕ → ℝ} {cap : ℕ → ℝ≥0∞} {W : ℕ → E → ℝ≥0∞}
    {U : ℕ → E → ℝ} {C : ℝ≥0∞}

variable {v : E → ℝ} {γ : E → ℝ} {a b K : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem Trial.at_site (h : Trial L g v w r C K) (hr : 0 < r) (i : ι) :
    v (L i) = g i := h.flat i _ (by rw [dist_self]; positivity)

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem Trial.from_site (h : Trial L g v w r C K) (hη : Profile η)
    (hr : 0 < r) (i : ι) (y : E) : bond η r w v (L i) y = 0 := by
  rcases le_or_gt (dist y (L i)) (2*r) with he | he
  · exact equal_cost ((h.flat i y he).trans (h.at_site hr i).symm) _ _ _
  exact beyond hη hr he _ _

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem Trial.to_site (h : Trial L g v w r C K) (hη : Profile η)
    (hr : 0 < r) (x : E) (i : ι) : bond η r w v x (L i) = 0 := by
  rcases le_or_gt (dist (L i) x) (2*r) with he | he
  · rw [dist_comm] at he
    exact equal_cost ((h.at_site hr i).trans (h.flat i x he).symm) _ _ _
  exact beyond hη hr he _ _

omit [MeasurableSpace E] [BorelSpace E] in
theorem Trial.row (h : Trial L g v w r C K) (hη : Profile η)
    (hr : 0 < r) (x : E) (n : ℕ) (z : ℕ → E) :
    (∑ j : Fin n ⊕ ι, bond η r w v x (node z L n j)) ≤
      edgeCost η C K * ENNReal.ofReal r ^ 2 * count z n x (2*r) := by
  rw [Fintype.sum_sum_type,count,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  simp only [node,Sum.elim_inr,Sum.elim_inl,h.to_site hη hr,Finset.sum_const_zero,add_zero]
  exact Finset.sum_le_sum fun i _ => h.edge hη hr x _

theorem Trial.graph_bound [IsProbabilityMeasure μ] (h : Trial L g v w r C K)
    (hη : Profile η) (hr : 0 < r) (hn : 0 < n)
    (ht : Fits μ z n r T) {B : ℝ} (hg : Growth μ d B) (hb : 0 < B) :
    graph z L n d η r w v ≤ edgeCost η C K * ENNReal.ofReal (B*3^d) := by
  rw [graph, ENNReal.div_le_iff (by positivity) (by finiteness),total,Fintype.sum_sum_type]
  have hz (i : ι) : (∑ j : Fin n ⊕ ι, bond η r w v (node z L n (Sum.inr i))
      (node z L n j)) = 0 := Finset.sum_eq_zero fun _ _ => h.from_site hη hr _ _
  simp_rw [hz]
  rw [Finset.sum_const_zero,add_zero]
  let A := edgeCost η C K * ENNReal.ofReal r ^ 2 *
    ((n:ℝ≥0∞) * (ENNReal.ofReal (B*3^d) * ENNReal.ofReal r ^ d))
  apply le_trans (b := ∑ _i : Fin n, A)
  · apply Finset.sum_le_sum
    intro i _
    exact (h.row hη hr _ n z).trans
      (mul_le_mul_of_nonneg_left (neighbor_count ht hg hb hr hn _) zero_le)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add,
    show (n:ℝ≥0∞)^2 = n*n from sq _]
  unfold A
  exact le_of_eq (by ac_rfl)

end NonLocalLib.Application.G8.Voids
