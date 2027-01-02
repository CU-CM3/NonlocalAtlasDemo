module

public import NonLocalLib.Application.P4Constraints
public import NonLocalLib.Kernel.AffineWork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# P4 · From the physical form to affine equilibrium

The reference displacement fixes the imposed volume data. Work is
measured relative to it. Changing the reference within the same class
adds a constant to the potential.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

open Kernel.PositiveWork

/-- Potential of a displacement relative to a chosen lift. -/
def potential18 (w : V → V → ℝ) (κ η : V → ℝ) (F : Fields s → ℝ)
    (g u : Fields s) := work18 w κ η u u / 2 - F (u - g)

/-- Equilibrium under a closed set of linear constraints. The equation
and uniqueness concern only the specified data and work. The estimate
and strict minimality are conclusions, never uniqueness hypotheses. -/
theorem affine_equilibrium (H : Coefficients s w κ η) (hs : IsConnected s)
    (W : Submodule ℝ (Fields s)) [CompleteSpace W]
    (lower : ∃ c > 0, ∀ v ∈ W, c * ‖v‖ ≤ norm18 s w κ η v)
    (F : Fields s → ℝ) (g : Fields s) {m : ℝ} (hm : 0 ≤ m)
    (add : ∀ u ∈ W, ∀ v ∈ W, F (u + v) = F u + F v)
    (scale : ∀ (t : ℝ), ∀ v ∈ W, F (t • v) = t * F v)
    (bound : ∀ v ∈ W, |F v| ≤ m * norm18 s w κ η v) :
    (∀ u, u - g ∈ W → ∀ v ∈ W, HasDerivAt
      (fun t : ℝ => potential18 w κ η F g (u + t • v)) (work18 w κ η u v - F v) 0) ∧
    ∃ u : Fields s, u - g ∈ W ∧ (∀ v ∈ W, work18 w κ η u v = F v) ∧
      (∀ y : Fields s, y - g ∈ W → (∀ v ∈ W, work18 w κ η y v = F v) → y = u) ∧
      norm18 s w κ η u ≤ m + sInf {r | ∃ d : Fields s, d - g ∈ W ∧ r = norm18 s w κ η d} ∧
      ∀ y : Fields s, y - g ∈ W → y ≠ u →
        potential18 w κ η F g u < potential18 w κ η F g y := by
  obtain ⟨B, eq⟩ := work_continuous H hs
  have root (v : Fields s) : Real.sqrt (B v v) = norm18 s w κ η v := by
    rw [eq, work_root H hs.nonempty]
  have symm (u v : Fields s) : B u v = B v u := by
    rw [eq, eq, work_symm w κ η u v]
  have pos (v : Fields s) : 0 ≤ B v v := (eq v v).symm ▸ work_nonneg H hs.nonempty v
  have pot (v : Fields s) : energyAt B F g v = potential18 w κ η F g v := by
    rw [energyAt, potential18, eq]
  have load : Load W B F m :=
    ⟨hm, add, scale, fun v hv => by rw [root]; exact bound v hv⟩
  obtain ⟨C, _, upper⟩ := work_upper H hs
  obtain ⟨c, hc, low⟩ := lower
  have coercive := restricted_coercive B W pos hc (by
    intro x hx
    rw [root]
    exact low x hx)
  constructor
  · intro u hu v hv
    simpa only [pot, eq] using first_variation symm load hu hv
  obtain ⟨u, ⟨hu, h⟩, unique⟩ := affine_unique B coercive C
    (by intro x; rw [eq]; exact upper x) load g
  refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
  · simpa only [eq] using h
  · intro y hy sol
    exact unique y ⟨hy, by simpa only [eq] using sol⟩
  · simpa only [root] using trace_bound symm pos load u g hu h
  · intro y hy hne
    have hz : y - u ∈ W := by simpa using W.sub_mem hy hu
    have nz : 0 < Real.sqrt (B (y - u) (y - u)) := by
      rw [root]
      exact (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).trans_le (low _ hz)
    have hpos := Real.sqrt_pos.mp nz
    have e := excess symm load hu hy h
    rw [pot, pot] at e
    linarith only [hpos, e]

#print axioms affine_equilibrium

end NonLocalLib.Application.P4.Body
