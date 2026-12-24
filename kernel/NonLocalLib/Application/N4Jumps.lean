module

public import NonLocalLib.Kernel.JumpEnergy

/-!
# N4 · One-dimensional fractional energy of a zero-extended step function
-/

public section

namespace NonLocalLib.Application.N4Jumps

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.BondScale

-- claim: N4-result-5@1
/-- Discussion after (15), p. 1374. In one dimension a bounded L²
function constant between finitely many nodes and having a genuine jump
has finite whole-line fractional translation energy exactly below order
one half. The upper estimate counts every node, including exterior
jumps. The lower estimate needs only the two distinct one-sided limits.
Use the zero extension as u. This does not prove density of any mesh
family or cover higher dimensions. -/
theorem stepThreshold {u : ℝ → ℝ} {nodes : Finset ℝ} {M a b c α : ℝ}
    (hs : 0 < α) (hu : Square u) (mesh : MeshStep u nodes M)
    (left : Tendsto u (𝓝[<] a) (𝓝 b)) (right : Tendsto u (𝓝[>] a) (𝓝 c))
    (diff : b ≠ c) :
    Integrable (fun t : ℝ => |t| ^ (-1 - 2 * α) * shift univ u t) ↔ α < 1 / 2 := by
  rw [← half_iff]
  exact ⟨fun h => h.lt_half_of_jump hu left right diff,
    fun h => half_of_bound hu hs h (fun _ ht => mesh.shift_le hu ht)⟩

#print axioms stepThreshold

end NonLocalLib.Application.N4Jumps
