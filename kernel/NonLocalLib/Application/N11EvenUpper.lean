module

public import NonLocalLib.Application.N11QuasiUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — the upper half of the orders at one element scale

These estimates use the whole-space representation of the stiffness,
so they do not depend on any particular subdivision of the boundary.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {d : ℕ} [NeZero d] {s C h c : ℝ}

def evenCost (d : ℕ) (s C : ℝ) :=
  (2*((d:ℝ)+1)) * capCost d (2*s) (supportFactor d C) 1 *
    meshCost d (2*s) / (volumeFactor d C)^(1-2*s/d)

theorem evenCost_pos (d : ℕ) (s : ℝ) (hc : 0 < C) : 0 < evenCost d s C := by
  have hb := (factors_pos d hc).1
  have hu := cap_pos d (2*s) (supportFactor d C) 1
  have hv := meshCost_pos d (2*s)
  unfold evenCost
  positivity

theorem even_upper {ι : Type*} [Fintype ι] [Nonempty ι] {φ : ι → Space d → ℝ}
    (m : Triangulation φ (2*s) C h h) (hp : 0 < s) (hs : 2*s < d) (hl : s < 1)
    (hc : 0 < c) :
    let F := evenCost d s C * (Fintype.card ι:ℝ)^(2*s/d)
    spectralRatio (stiffness (2*s) c φ) ≤ F ∧
    spectralRatio (symmetricStiffness (2*s) c φ) ≤ F := by
  obtain ⟨hu,hv,h₁,h₂⟩ := m.p1_spectra hp hs hl hc
  have hb := m.mesh.pos
  have hh := m.first
  have hn : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · refine (bound_ratio _ (by positivity) (by positivity) h₁).trans_eq ?_
    rw [evenCost,Real.rpow_neg hn.le]
    field_simp
  refine (bound_ratio _ (by positivity) (by positivity) h₂).trans_eq ?_
  rw [evenCost,Real.rpow_neg hn.le]
  field_simp

#print axioms even_upper

end NonLocalLib.Application.N11.Critical.Triangulation
