module

public import NonLocalLib.Application.G8BarrierContacts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the unnormalized equation (15) to minimum energy for every solution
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

/-- Equation (15) with the common positive scalar in (16) removed.
The coefficient is the sum of the two truncated weights. -/
def solves (z : ℕ → E) (L : ι → E) (g : ι → ℝ) (n : ℕ)
    (η : ℝ → ℝ) (r : ℝ) (w : E → ℝ≥0∞) (u : E → ℝ) : Prop :=
  (∀ i, u (L i) = g i) ∧
  ∀ i : Fin n ⊕ ι, node z L n i ∉ range L →
    ∑ j : Fin n ⊕ ι, ((w (node z L n i)).toReal + (w (node z L n j)).toReal) *
      η (dist (node z L n j) (node z L n i) / r) *
      (u (node z L n j) - u (node z L n i)) = 0

omit [Fintype ι] in
theorem coeff (hη : Profile η) (hr : 0 < r) (w : E → ℝ≥0∞) (x y : E) :
    contact η r w x y + contact η r w y x =
      ((w x).toReal + (w y).toReal) * η (dist y x / r) := by
  have hn : 0 ≤ η (dist y x / r) := by
    have hh := hη.mono (mem_Ici.mpr (show 0 ≤ dist y x / r by positivity))
      (mem_Ici.mpr (show 0 ≤ dist y x / r + 3 by positivity))
      (by linarith)
    rw [hη.vanishes _ (by linarith only [show 0 ≤ dist y x / r by positivity])] at hh
    exact hh
  rw [contact,contact,dist_comm x y,ENNReal.toReal_ofReal hn,add_mul]

theorem harmonic_min (hη : Profile η) (hr : 0 < r) (hw : ∀ x, w x ≠ ⊤)
    (hs : solves z L g n η r w u) : Minimizes z L g n d η r w u := by
  refine ⟨hs.1,?_⟩
  intro v hv
  rw [graph,graph,total_identity hw,total_identity hw]
  apply ENNReal.div_le_div_right
  apply ENNReal.ofReal_le_ofReal
  apply solves_min
  · intro i j
    unfold matrix contact
    positivity
  intro i
  by_cases h : node z L n i ∈ range L
  · obtain ⟨j,hj⟩ := h
    left
    rw [Function.comp_apply,Function.comp_apply,← hj,hv,hs.1]
  right
  simpa only [laplacian,matrix,coeff hη hr,Function.comp_apply] using hs.2 i h

omit [MetricSpace E] in
theorem finite_cap (γ : E → ℝ) (hz : ζ ≠ ⊤) (x : E) : capped L γ ζ x ≠ ⊤ := by
  rw [capped]
  split_ifs
  · exact hz
  exact ne_top_of_le_ne_top hz (min_le_right _ _)

#print axioms harmonic_min

end NonLocalLib.Application.G8.Barrier
