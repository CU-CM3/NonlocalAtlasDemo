module

public import NonLocalLib.Application.N11ExteriorPatch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — spectral ratios under local exterior control

These are bounds for the full-space zero-extension stiffness matrix.
The symmetric scaling has the same eigenvalues as left scaling by the
inverse diagonal. No singular-value claim is made.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {d : ℕ} {ι : Type*} [Fintype ι] {t C K hmin h : ℝ} {φ : ι → Space d → ℝ}
variable [NeZero d] {c : ℝ} (m : Triangulation φ t C hmin h)

theorem exterior_plain (ht : 0 < t) (hs : t < d) (h2 : t < 2)
    (hc : 0 < c) (hk : 0 < K) (hz : m.ExteriorAtScale K) :
    spectrum ℝ (stiffness t c φ) ⊆ Set.Icc
      (c * volumeFactor d C / collarFactor d t K * hmin^((d:ℝ)-t))
      (c * (2*((d:ℝ)+1)) * capCost d t (supportFactor d C) 1 * h^((d:ℝ)-t)) := by
  apply N11.rayleigh
  · intro v
    rw [m.mesh.quadratic ht h2]
    have hb := m.mesh.pos
    have hc' := collar_pos d t hk
    have ha := (mul_le_mul_of_nonneg_left (m.weight_min hs v) hb.le).trans
      (m.exterior_weighted ht h2 hk hz v)
    field_simp
    linarith only [ha]
  intro v
  rw [m.mesh.quadratic ht h2]
  exact (mul_le_mul_of_nonneg_left (m.mesh.unweighted_upper ht hs h2 v) hc.le).trans_eq
    (by ring)

theorem exterior_scaled (ht : 0 < t) (hs : t < d) (h2 : t < 2)
    (hc : 0 < c) (hk : 0 < K) (hz : m.ExteriorAtScale K) :
    spectrum ℝ (symmetricStiffness t c φ) ⊆ Set.Icc
      (volumeFactor d C / (capCost d t (supportFactor d C) 1 * collarFactor d t K))
      (2*((d:ℝ)+1)) := by
  apply N11.rayleigh
  · intro v
    rw [m.mesh.symmetric_quadratic ht h2,← m.mesh.scaled_norm ht hs h2 hc v]
    let a := inverseRoot t c φ v
    let U := capCost d t (supportFactor d C) 1
    have hu : 0 < U := cap_pos ..
    have hw := collar_pos d t hk
    have eq : volumeFactor d C * (∑ i, (a i)^2 * energy t (φ i)) ≤
        U * (collarFactor d t K * energy t (field φ a)) := by
      refine (mul_le_mul_of_nonneg_left (m.weight_diagonal ht hs h2 a) m.mesh.pos.le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (m.exterior_weighted ht h2 hk hz a) hu.le
    unfold U at eq hu
    unfold a at eq
    field_simp
    linarith only [eq]
  intro v
  rw [m.mesh.symmetric_quadratic ht h2,← m.mesh.scaled_norm ht hs h2 hc v]
  exact (mul_le_mul_of_nonneg_left (m.mesh.upper ht h2 (inverseRoot t c φ v)).2 hc.le).trans_eq
    (by ring)

/-- Spectral ratios on a mesh with exterior balls at the element scale. -/
def exteriorCost (d : ℕ) (t C K : ℝ) :=
  2*((d:ℝ)+1) * capCost d t (supportFactor d C) 1 * collarFactor d t K / volumeFactor d C

theorem exterior_ratios [Nonempty ι] (ht : 0 < t) (hs : t < d) (h2 : t < 2)
    (hc : 0 < c) (hk : 0 < K) (hz : m.ExteriorAtScale K) :
    spectralRatio (stiffness t c φ) ≤ exteriorCost d t C K * (h/hmin)^((d:ℝ)-t) ∧
    spectralRatio (symmetricStiffness t c φ) ≤ exteriorCost d t C K := by
  have hh := m.first.trans_le ((m.bounds (m.select (Classical.arbitrary ι))).1.trans
    (m.bounds _).2)
  have hm := m.first
  have hb : 0 < volumeFactor d C := m.mesh.pos
  have hu := cap_pos d t (supportFactor d C) 1
  have hw := collar_pos d t hk
  constructor
  · refine (bound_ratio _ (by positivity) (by positivity)
      (m.exterior_plain ht hs h2 hc hk hz)).trans_eq ?_
    rw [exteriorCost,Real.div_rpow hh.le hm.le]
    field_simp
  refine (bound_ratio _ (by positivity) (by positivity)
    (m.exterior_scaled ht hs h2 hc hk hz)).trans_eq ?_
  rw [exteriorCost]
  field_simp

#print axioms exterior_plain
#print axioms exterior_scaled
#print axioms exterior_ratios

end NonLocalLib.Application.N11.Critical.Triangulation
