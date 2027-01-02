module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Directional normalization for concentrating kernels

Surface area on the Euclidean sphere is the polar measure induced by
Lebesgue volume. The squared direction cosine is nonzero at the chosen
unit vector, which suffices for positivity in every positive dimension.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RadialMass

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

variable {d : ℕ}

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

def angular (e : Ambient d) :=
  ∫ z : sphere (0 : Ambient d) 1, |⟪e,z.val⟫|^2 ∂(volume : Measure (Ambient d)).toSphere

theorem angular_pos {e : Ambient d} (he : ‖e‖ = 1) : 0 < angular e := by
  have hf : Continuous (fun z : sphere (0 : Ambient d) 1 => |⟪e,z.val⟫|^2) :=
    ((continuous_const.inner continuous_subtypeVal).abs.pow 2)
  have hm : e ∈ sphere (0 : Ambient d) 1 := by simpa using he
  apply integral_pos_of_integrable_nonneg_ne_zero (x := ⟨e,hm⟩) hf
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun _ => sq_nonneg _)
  simp [he]

def target (i : Fin d) := 2 / angular (EuclideanSpace.single i 1)

theorem target_pos (i : Fin d) : 0 < target i := by
  exact div_pos (by norm_num) (angular_pos (by simp))

end NonLocalLib.Kernel.RadialMass
