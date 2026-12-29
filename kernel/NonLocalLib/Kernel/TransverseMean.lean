module
public import NonLocalLib.Kernel.LineTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting unbounded scalar traces to every transverse set with a tangent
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

variable {a b t : ℝ} {v : E → ℝ} {G : Screen e → ℝ} {z : Screen e}

variable {k : ℕ} {w : E → ℝ}

theorem recover_weak_trace (J : Set E) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (ho : IsOpen D) (F : SectionField D w e)
    (hv : Measurable v) (hi : Integrable v volume) (hv' : w =ᵐ[volume.restrict D] v)
    (hl : ∀ᵐ z ∂volume, lineValues D v e z) :
    ∀ᵐ x ∂surface k E, x ∈ J → x ∈ D → ∀ n, ‖n‖ = 1 → flatAt J x n →
      ⟪n,e⟫ ≠ 0 → ∃ c, capTrace v x n c := by
  have hh := ae_all_iff.mpr fun m : ℕ =>
    recover_on_set J hd he ((crop_cont m).measurable.comp hv) (crop_integrable hi m)
      (Nat.cast_nonneg m) (Eventually.of_forall fun y => (crop_size m (v y)).1)
      (hl.mono fun _ h => h.crop_all m)
  have ht := ae_all_iff.mpr fun i =>
    graph_lift_ae hd he (inverse_control J e i) (by positivity)
      (tails_on_lines ho he F hv hi hv')
  filter_upwards [hh,ht] with x hx hx' hJ hD n hn hf ht'
  obtain ⟨i,hu⟩ := on_piece he hn ht' hf hJ
  have h := hx' i hu
  obtain ⟨⟨t,y⟩,rfl⟩ := (frame he).surjective x
  rw [frame_apply,screen_point] at h
  rw [frame_apply] at hx hJ hD hf ⊢
  exact h t hD n (fun m => hx m hJ hD n hn hf ht')

#print axioms recover_weak_trace

end NonLocalLib.Kernel.Slicing
