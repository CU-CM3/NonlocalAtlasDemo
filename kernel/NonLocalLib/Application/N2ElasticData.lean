module

public import NonLocalLib.Application.N2Stress
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# N2 · Angular coordinates for the isotropic elastic energy

The moment measure includes the square of the bond length. This makes
it finite for every normalized profile, including a singular kernel.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module NonLocalLib.Kernel.Isotropic
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N2.Elastic

abbrev Mat (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ

def momentLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℝ → ℝ) : Measure E :=
  volume.withDensity fun z => ENNReal.ofReal (k ‖z‖ * ‖z‖ ^ 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def probe (i j : Fin (finrank ℝ E)) (z : E) : ℝ :=
  (⟪stdOrthonormalBasis ℝ E i,z⟫ * ⟪stdOrthonormalBasis ℝ E j,z⟫) / ‖z‖ ^ 2

def stretch (A : Mat E) (z : E) := ∑ i, ∑ j, A i j * probe i j z

def navier (K α : ℝ) (A B : Mat E) : ℝ :=
  let d := (finrank ℝ E : ℝ)
  let μ := α / (d + 2)
  let lam := K - 2 * α / (d * (d + 2))
  ∑ i, ∑ j, (2 * μ * ((A i j + A j i) / 2) +
    lam * (∑ l, A l l) * (if i = j then 1 else 0)) * B i j

end NonLocalLib.Application.N2.Elastic
