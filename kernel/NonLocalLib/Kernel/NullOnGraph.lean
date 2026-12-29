module
public import NonLocalLib.Kernel.NullSlices
public import NonLocalLib.Kernel.TraceColumn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving exceptional sets from a screen to its transverse graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {L K σ δ η ε t s u : ℝ} {P : Set E} {z y : Screen e}

variable {k : ℕ}

theorem graph_distance (he : ‖e‖ = 1) (hg : graphControl J e L) {a b : E}
    (ha : a ∈ J) (hb : b ∈ J) :
    dist a b ≤ L * dist (screenMap e a) (screenMap e b) := by
  obtain ⟨⟨u,y⟩,rfl⟩ := (frame he).surjective a
  obtain ⟨⟨t,z⟩,rfl⟩ := (frame he).surjective b
  rw [frame_apply] at ha hb
  rw [frame_apply,frame_apply,screen_point,screen_point]
  exact hg _ _ _ _ hb ha

theorem graph_lift_ae (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (hg : graphControl J e L) (hL : 0 < L) {Q : Screen e → Prop}
    (hq : ∀ᵐ z ∂volume, Q z) :
    ∀ᵐ x ∂surface k E, x ∈ J → Q (screenMap e x) := by
  let F := Function.invFunOn (screenMap e) J
  let A := screenMap e '' J ∩ {z | ¬ Q z}
  have ha : volume A = 0 := measure_mono_null inter_subset_right (ae_iff.mp hq)
  have hF : LipschitzOnWith L.toNNReal F A := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz y hy
    obtain ⟨hz1,hz2⟩ := Function.invFunOn_pos hz.1
    obtain ⟨hy1,hy2⟩ := Function.invFunOn_pos hy.1
    have hb := graph_distance he hg hz1 hy1
    rw [hz2,hy2] at hb
    rw [Real.coe_toNNReal _ hL.le]
    exact hb
  have hinj : InjOn (screenMap e) J := by
    intro a ha b hb heq
    exact dist_le_zero.mp (by simpa [heq] using graph_distance he hg ha hb)
  have h := surface_image hF k
  have hde := dim_screen he
  rw [surface_eq (show finrank ℝ (Screen e) = k by omega),ha,mul_zero] at h
  have he' := nonpos_iff_eq_zero.mp h
  rw [ae_iff]
  apply measure_mono_null _ he'
  intro x hx
  obtain ⟨hx,hn⟩ := not_imp.mp hx
  exact ⟨_,⟨⟨x,hx,rfl⟩,hn⟩,hinj.leftInvOn_invFunOn hx⟩

#print axioms graph_distance
#print axioms graph_lift_ae

end NonLocalLib.Kernel.Slicing
