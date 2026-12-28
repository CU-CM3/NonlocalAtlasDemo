module

public import NonLocalLib.Application.G8VoidsBuffer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A global Lipschitz field matching arbitrary finite label values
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

def field (L : ι → E) (g : ι → ℝ) (a : ℝ) (x : E) :=
  ∑ i, (g i/a) * tent a (L i) x

def lip (g : ι → ℝ) (a : ℝ) := ∑ i, |g i/a|

omit [MeasurableSpace E] [BorelSpace E] in
theorem extension_bound (L : ι → E) (g : ι → ℝ) (a : ℝ) (x y : E) :
    |field L g a y - field L g a x| ≤ lip g a * dist y x := by
  rw [field,field,← Finset.sum_sub_distrib,lip,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (tent_lip _ _ _ _) (abs_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem Buffer.on (h : Buffer D L a) (g : ι → ℝ) (i : ι)
    (hx : dist x (L i) ≤ a) : field L g a x = g i := by
  classical
  rw [field,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),tent_on h.pos hx,
    div_mul_cancel₀ _ h.pos.ne']
  intro j _ hj
  have he := h.apart j i hj
  have hk : 2*a ≤ dist x (L j) := by
    linarith only [h.pos,he,hx,dist_triangle (L j) x (L i),dist_comm (L j) x]
  rw [tent_off h.pos hk,mul_zero]

omit [MeasurableSpace E] [BorelSpace E] in
theorem Buffer.off (h : Buffer D L a) (g : ι → ℝ) (hx : ∀ i, 2*a ≤ dist x (L i)) :
    field L g a x = 0 := by
  exact Finset.sum_eq_zero fun i _ => by rw [tent_off h.pos (hx i),mul_zero]

def shell (L : ι → E) (a : ℝ) :=
  (⋃ i, closedBall (L i) (3*a)) ∩ ⋂ i, {x : E | a/2 ≤ dist x (L i)}

omit [MeasurableSpace E] [BorelSpace E] in
theorem Buffer.where_changes (h : Buffer D L a) (g : ι → ℝ) {y : E}
    (hd : dist y x ≤ a/2) (he : field L g a y ≠ field L g a x) :
    x ∈ shell L a := by
  constructor
  · by_contra hn
    have hh (i : ι) : 3*a < dist x (L i) := by
      by_contra! hl
      exact hn (mem_iUnion.mpr ⟨i,mem_closedBall.mpr hl⟩)
    have hy (i : ι) : 2*a ≤ dist y (L i) := by
      linarith only [h.pos,hh i,hd,dist_triangle x y (L i),dist_comm y x]
    exact he ((h.off g hy).trans (h.off g (fun i => by linarith only [h.pos,hh i])).symm)
  apply mem_iInter.mpr
  intro i
  change a/2 ≤ dist x (L i)
  by_contra! hx
  have hy : dist y (L i) ≤ a := by linarith only [hx,hd,dist_triangle y x (L i)]
  exact he ((h.on g i hy).trans (h.on g i (x := x) (by linarith only [hx,h.pos])).symm)

end NonLocalLib.Application.G8.Voids
