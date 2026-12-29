module
public import NonLocalLib.Application.I6ProjectedOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · From the horizontal first-order estimate to projected duality

For a finite-dimensional bottom space the orthogonal projection is
computed using the pivot norm. Only the primal graded estimate is
used for the projected adjoint.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Mesh
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

variable [CompleteSpace H] [CompleteSpace E] [CompleteSpace F]
  {W : Submodule ℝ H} [W.HasOrthogonalProjection] {V : Submodule ℝ E}
  [V.HasOrthogonalProjection] {D : Slab B E s Y}
  {U : Submodule ℝ F} [U.HasOrthogonalProjection] (G : Mesh D U V γ M L)

include G

omit [CompleteSpace E] [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] in
theorem bottom_means (hw : U.map B.inc.toLinearMap ≤ W) :
    B.Means W ((1+L)/M) := by
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr G.layers
  have hL := G.base.1
  have he : L/M ≤ (1+L)/(M:ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hm.le
  refine ⟨hL.trans he,fun v => ⟨B.inc (U.starProjection v),
    hw (Submodule.mem_map.mpr ⟨_,U.starProjection_apply_mem v,rfl⟩),?_⟩⟩
  rw [← map_sub]
  exact (G.base.weak v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem projected_grid {k N Q : ℝ} {n : ℕ} (hk : 0 < k)
    (hw : U.map B.inc.toLinearMap ≤ W) (iv : B.Inverse W (k*M))
    (hN : 0 < N) (hq : 0 ≤ Q) (count : N ≤ (Q * M)^(n+1))
    {x : H} (hx : B.sob (1-s) x R) :
    let c := firstFactor s γ L B.c
    ‖state D.J x - discrete D.J V x‖ ≤
      ((1+L)^s+c*k^(1-s))*c*Q^(1+s)*countRate Y (2*s) (1+s) N n * R := by
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr G.layers
  have hL : 0 ≤ L := by simpa only [zero_mul] using (le_div_iff₀ hm).mp G.base.1
  exact projected_count G.height G.layers (by positivity) hk (Real.sqrt_nonneg _) hN hq count
    (G.bottom_means hw) iv (G.primal hx)
    (fun p _ _ hp => ⟨_, extension_mem D.J V p, G.primal hp⟩) hx.1

#print axioms bottom_means
#print axioms projected_grid

end NonLocalLib.Application.I6.Graded.Mesh
