module

public import NonLocalLib.Application.N11CornerMesh
public import NonLocalLib.Kernel.CornerFaces
public import NonLocalLib.Application.N11PhysicalFaces
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — assemble the actual area and boundary terms on the corner mesh

The cell permutation transports the explicit edge matching. The proof
uses the geometric-face formula for the paper's stiffness matrix, and
compares left diagonal scaling through equality of spectra.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Graded

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Corner NonLocalLib.Kernel.Slicing

variable {n : ℕ} {t s : ℝ}

def faces (n : ℕ) (ht : t < 1) (i : Fin (mesh n ht).count) :
    Walls ((mesh n ht).T i) (Fin 3) := sides (cells n i)

def relabel (n : ℕ) := (cells n).prodCongr (Equiv.refl (Fin 3))

def links (n : ℕ) (ht : t < 1) : Walls.Matching (faces n ht) where
  mate := ((relabel n).trans paired.toPerm).trans (relabel n).symm
  twice a := by
    change (relabel n).symm (partner (relabel n ((relabel n).symm (partner (relabel n a))))) = a
    rw [Equiv.apply_symm_apply,paired]
    exact (relabel n).symm_apply_apply a
  pair a h := by
    let b := (relabel n).symm (partner (relabel n a))
    have hm : partner (relabel n a) ≠ relabel n a := by
      intro he
      apply h
      change (relabel n).symm (partner (relabel n a)) = a
      rw [he]
      exact (relabel n).symm_apply_apply a
    have ho : Opposite (relabel n a) (relabel n b) := by
      rw [show relabel n b = partner (relabel n a) from Equiv.apply_symm_apply ..]
      exact matched _ hm
    exact ⟨ho.1,ho.2.1,ho.2.2.symm⟩

variable (n : ℕ) (ht : 2*s < 1)

def assembled := (mesh n ht).paperMatrix (links n ht).interfaces
def leftScaled := (mesh n ht).rowScaled (links n ht).interfaces

theorem formulas (hp : 0 < s) (i j : Node n) :
    entry (2*s) (Triangulation.normalizer 2 s/2) basis i j =
      Triangulation.normalizer 2 s / 2 *
        (∫ x in tile .tip 1, ∫ y in tile .tip 1, mixed (2*s) (basis i) (basis j) (x,y)) +
      Triangulation.normalizer 2 s / (2*s) *
        ∫ x in tile .tip 1, basis i x * basis j x * (mesh n ht).geometricFlux (links n ht) x := by
  have e := (mesh n ht).geometric_entry (links n ht) hp (by linarith) i j
  rwa [domain] at e

theorem left_formula (hp : 0 < s) (v : Coeff (Node n)) (i : Node n) :
    leftScaled n ht v i = assembled n ht v i /
      (mesh n ht).paperEntry (links n ht).interfaces i i :=
  (mesh n ht).row_formula (links n ht).interfaces hp (by norm_num; linarith)
    (by linarith) v i

open Triangulation

/-- Uniform in the refinement depth. The unscaled bound depends only
on the grading ratio. The scaled one is independent even of that ratio. -/
theorem corner_ratios (hp : 0 < s) :
    spectralRatio (assembled n ht) ≤ exteriorCost 2 (2*s) 64 4 *
      (2/(2*scale n))^((2:ℝ)-2*s) ∧
    spectralRatio (leftScaled n ht) ≤ exteriorCost 2 (2*s) 64 4 := by
  have hl : s < 1 := by linarith
  have hs : 2*s < ((2:ℕ):ℝ) := by norm_num; linarith
  have h₂ : 2*s < 2 := by linarith
  have hc := half_pos (normalizer_pos (d:=2) hp hl)
  have hz := (mesh n ht).exterior_ratios (by positivity) hs h₂ hc
    (by norm_num : (0:ℝ) < 4) (local_exterior n ht)
  obtain ⟨hA,hR⟩ := (mesh n ht).identify (links n ht).interfaces hp hl
  rw [assembled,hA]
  have he : spectrum ℝ (leftScaled n ht) =
      spectrum ℝ (symmetricStiffness (2*s) (normalizer 2 s/2) (basis (n:=n))) := by
    rw [leftScaled,(mesh n ht).row_spectrum (links n ht).interfaces hp hs hl,
      paperScaled,hA,hR,symmetricStiffness]
  refine ⟨by simpa using hz.1,?_⟩
  unfold spectralRatio
  rw [he]
  exact hz.2

#print axioms links
#print axioms formulas
#print axioms left_formula
#print axioms corner_ratios

end NonLocalLib.Application.N11.Critical.Graded
