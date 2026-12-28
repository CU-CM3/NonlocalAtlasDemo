module

public import NonLocalLib.Application.N11MeshDiagonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · Explicit spectral intervals for zero-extended nodal fields

Ainsworth and Glusa, arXiv:1708.03912v1 (2017), Theorem 5 on page 14.
The cell and hat geometry is specified in Mesh. This does not construct
that geometry from a particular formal library of triangulations.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Mesh

open MeasureTheory Real Filter Finset
open scoped Classical RealInnerProductSpace

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
  {t b A L hmin h c : ℝ} {φ : ι → Space d → ℝ}
  (m : Mesh φ t b A L hmin h)

include m

theorem quadratic (ht : 0 < t) (h2 : t < 2) (c : ℝ) (v : Coeff ι) :
    ⟪stiffness t c φ v,v⟫ = c * energy t (field φ v) :=
  stiffness_energy (fun i => (m.hat i).measurable) (fun i => (m.diagonal ht h2 i).1) v

theorem symmetric_quadratic (ht : 0 < t) (h2 : t < 2) (c : ℝ) (v : Coeff ι) :
    ⟪symmetricStiffness t c φ v,v⟫ =
      c * energy t (field φ (inverseRoot t c φ v)) := by
  unfold symmetricStiffness
  rw [LinearMap.comp_apply,LinearMap.comp_apply,symmetric_pair,m.quadratic ht h2]

variable [Nonempty ι]

theorem plain_spectrum (ht : 0 < t) (hs : t < d) (h2 : t < 2) (hc : 0 < c) :
    spectrum ℝ (stiffness t c φ) ⊆ Set.Icc
      ((c*b^(1-t/d)/meshCost d t) * (Fintype.card ι:ℝ)^(-(t/d)) * hmin^((d:ℝ)-t))
      ((c*(2*((d:ℝ)+1))*capCost d t A L)*h^((d:ℝ)-t)) := by
  apply N11.rayleigh
  · intro v
    have hn : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
    have hm := meshCost_pos d t
    rw [m.quadratic ht h2,rpow_neg hn.le]
    have hv := m.lower_unweighted ht hs h2 v
    field_simp
    linarith only [hv]
  · intro v
    rw [m.quadratic ht h2]
    exact (mul_le_mul_of_nonneg_left (m.unweighted_upper ht hs h2 v) hc.le).trans_eq (by ring)

theorem rescaled_spectrum (ht : 0 < t) (hs : t < d) (h2 : t < 2) (hc : 0 < c) :
    spectrum ℝ (symmetricStiffness t c φ) ⊆ Set.Icc
      ((b^(1-t/d)/(capCost d t A L * meshCost d t)) * (Fintype.card ι:ℝ)^(-(t/d)))
      (2*((d:ℝ)+1)) := by
  apply N11.rayleigh
  · intro v
    have hn : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
    have hm := meshCost_pos d t
    have hl := cap_pos d t A L
    rw [m.symmetric_quadratic ht h2,← m.scaled_norm ht hs h2 hc v,rpow_neg hn.le]
    have hv := m.weighted_diagonal ht hs h2 (inverseRoot t c φ v)
    field_simp
    linarith only [hv]
  · intro v
    rw [m.symmetric_quadratic ht h2,← m.scaled_norm ht hs h2 hc v]
    exact (mul_le_mul_of_nonneg_left (m.upper ht h2 (inverseRoot t c φ v)).2 hc.le).trans_eq
      (by ring)

omit m

-- claim: N11-t5@1
/-- Theorem 5, with explicit local geometric data. For an affine nodal
patch with one incident cell per node, locally controlled volumes,
bounded overlap, and either a piecewise inball decomposition or
a scaled Lipschitz bound on each hat, deduce both spectral intervals
without postulating any Rayleigh, diagonal, or Sobolev inequality.
The conversion from the paper's mesh terminology to these geometric
conditions and the identification of the exterior formulation remain
separate. No condition-number equality is asserted. -/
theorem intervals {s : ℝ} (m' : Mesh φ (2*s) b A L hmin h)
    (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) (hc : 0 < c) :
    let a := 1-2*s/d
    let U := capCost d (2*s) A L
    let V := meshCost d (2*s)
    let N := (Fintype.card ι:ℝ)^(-(2*s/d))
    0 < U ∧ 0 < V ∧
    spectrum ℝ (stiffness (2*s) c φ) ⊆ Set.Icc
      ((c*b^a/V)*N*hmin^((d:ℝ)-2*s)) ((c*(2*((d:ℝ)+1))*U)*h^((d:ℝ)-2*s)) ∧
    spectrum ℝ (symmetricStiffness (2*s) c φ) ⊆ Set.Icc
      (b^a/(U*V)*N) (2*((d:ℝ)+1)) := by
  have ht : 0 < 2*s := by positivity
  have h2 : 2*s < 2 := by linarith
  exact ⟨cap_pos ..,meshCost_pos ..,m'.plain_spectrum ht hs h2 hc,
    m'.rescaled_spectrum ht hs h2 hc⟩

#print axioms plain_spectrum
#print axioms rescaled_spectrum
#print axioms intervals
end NonLocalLib.Application.N11.Critical.Mesh
