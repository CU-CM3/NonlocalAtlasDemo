module

public import NonLocalLib.Application.N11SingleDiagonal
public import NonLocalLib.Application.N11RatioTest
public import NonLocalLib.Application.N11SpectralEndpoints
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — a lower test for both condition numbers

Combining the individual nodal lower bounds with the two extremal
Rayleigh comparisons eliminates the normalization of the operator.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {d : ℕ} {ι : Type*} [Fintype ι] {t C hmin h R : ℝ} {φ : ι → Space d → ℝ}
  (m : Triangulation φ t C hmin h) {z : Space d}

variable {s c : ℝ} [NeZero d] [Nonempty ι]

theorem tested_ratios (m : Triangulation φ (2*s) C hmin h)
    (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) (hc : 0 < c) (v : Coeff ι) :
    let e := energy (2*s) (field φ v)
    let L := volumeFactor d C ^ (1-2*s/d)*hmin^((d:ℝ)-2*s)*‖v‖^2
    let M := meshCost d (2*s)
    L ≤ M * (spectralRatio (stiffness (2*s) c φ) * e) ∧
    L ≤ M * (spectralRatio (symmetricStiffness (2*s) c φ) * e) := by
  have ht : 0 < 2*s := by positivity
  have h2 : 2*s < 2 := by linarith
  have he := m.mesh.sum_diagonal ht hs h2 v
  obtain ⟨ha,hb⟩ := m.p1_endpoints hp hs hl hc
  have hi := m.mesh.entries_positive ht hs h2 hc
  have aux (K : ℝ) (hk : (∑ i, (v i)^2 * entry (2*s) c φ i i) ≤
      K * ⟪stiffness (2*s) c φ v,v⟫) :
      (∑ i, (v i)^2 * energy (2*s) (φ i)) ≤ K * energy (2*s) (field φ v) := by
    apply le_of_mul_le_mul_left _ hc
    rw [m.mesh.quadratic ht h2] at hk
    simp only [entry_self,mul_left_comm _ c,← mul_sum] at hk
    exact hk
  exact ⟨he.trans (mul_le_mul_of_nonneg_left (aux _ (plain_test ha v)) (meshCost_pos ..).le),
    he.trans (mul_le_mul_of_nonneg_left (aux _ (scaled_test hb hi v)) (meshCost_pos ..).le)⟩

#print axioms tested_ratios

end NonLocalLib.Application.N11.Critical.Triangulation
