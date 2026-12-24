module

public import NonLocalLib.Kernel.DiracBoundary

/-! # C2, boundary action on a rectangular box -/

public section

open NonLocalLib.Kernel.DiracKernel MeasureTheory Set

namespace NonLocalLib.Application.C2

-- claim: C2-P5.3@1
/-- Proposition 5.3, (5.3), pp. 20–21, for rectangular boxes in every
positive dimension. Apply the Dirac derivatives to the symmetric and
tested adjoint slices. The resulting weak flux is the sum over the
oriented faces, and vanishes on tests supported in the open box.
The proof uses the divergence theorem for boxes. Curved boundaries
and general trace spaces remain outside this result. -/
theorem diracBoundary {n : ℕ} {a b : BoxSpace n} (hle : a ≤ b)
    (u : Test (BoxSpace n)) (ν : Fin (n + 1) → Test (BoxSpace n × BoxSpace n)) :
    (∫ x in Icc a b, volumeFlux u ν x) = faceFlux u ν a b ∧
      ((∀ x, u x ≠ 0 → ∀ i, a i < x i ∧ x i < b i) →
        (∫ x in Icc a b, volumeFlux u ν x) = 0) := by
  rw [volumeFlux_eq_faceFlux u ν hle]
  refine ⟨rfl, fun hu => ?_⟩
  have upper (i : Fin (n + 1)) (z : Fin n → ℝ) :
      u (Fin.insertNth i (b i) z) = 0 := by
    by_contra h
    simpa using (hu _ h i).2
  have lower (i : Fin (n + 1)) (z : Fin n → ℝ) :
      u (Fin.insertNth i (a i) z) = 0 := by
    by_contra h
    simpa using (hu _ h i).1
  simp [faceFlux, upper, lower]

#print axioms diracBoundary

end NonLocalLib.Application.C2
