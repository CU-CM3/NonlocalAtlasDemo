module

public import NonLocalLib.Application.N11CellPieces

/-!
# N11 · Spectra on a finite P1 mesh

Ainsworth and Glusa, arXiv:1708.03912v1, Theorem 5, first two displays.
Use the mesh hypotheses of the finite element setup, including local
comparability across a vertex. The constants displayed depend only on
the dimension, order, mesh quality, and operator normalization.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Finset
open scoped Classical RealInnerProductSpace

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [Nonempty ι]
  {s C hmin h c : ℝ} {φ : ι → Space d → ℝ}

-- claim: N11-t5@1
/-- Spectral bounds from P1 mesh data, for the full-space integral
with zero extension. For s < 1/2 boundary nodes may be retained. For
s ≥ 1/2 a zero trace is used. This establishes the two intervals,
leaving the exterior-to-boundary conversion and the interpretation
of condition numbers separate. -/
theorem p1_spectra (m : Triangulation φ (2*s) C hmin h)
    (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) (hc : 0 < c) :
    let b := volumeFactor d C
    let A := supportFactor d C
    let a := 1-2*s/d
    let U := capCost d (2*s) A 1
    let V := meshCost d (2*s)
    let N := (Fintype.card ι:ℝ)^(-(2*s/d))
    0 < U ∧ 0 < V ∧
    spectrum ℝ (stiffness (2*s) c φ) ⊆ Set.Icc
      ((c*b^a/V)*N*hmin^((d:ℝ)-2*s)) ((c*(2*((d:ℝ)+1))*U)*h^((d:ℝ)-2*s)) ∧
    spectrum ℝ (symmetricStiffness (2*s) c φ) ⊆ Set.Icc
      (b^a/(U*V)*N) (2*((d:ℝ)+1)) :=
  Mesh.intervals m.mesh hp hs hl hc

#print axioms p1_spectra
end NonLocalLib.Application.N11.Critical.Triangulation
