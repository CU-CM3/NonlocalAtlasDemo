module
public import NonLocalLib.Kernel.CapError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From vanishing exceptional volume to a mean trace for bounded functions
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
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

variable {M ε : ℝ}

theorem cap_split (hi : Integrable u volume) (hb : ∀ᵐ y ∂volume, ‖u y‖ ≤ M)
    (hp : MeasurableSet P) (hg : ∀ y ∈ P, ‖u y-c‖ ≤ ε) (he : 0 ≤ ε)
    (x n : E) (r : ℝ) :
    capError u x n c r ≤ volume.real (ball x r) * ε +
      volume.real (capRegion x n r ∩ Pᶜ) * (M+‖c‖) := by
  let S := capRegion x n r
  have hs : S ⊆ ball x r := inter_subset_left
  have hv : volume S < ∞ := (measure_mono hs).trans_lt measure_ball_lt_top
  have hf := cap_integrable hi x n c r
  have h1 : (∫ y in S ∩ P, ‖u y-c‖) ≤ volume.real (ball x r) * ε := by
    have hu : volume (S ∩ P) < ∞ := (measure_mono inter_subset_left).trans_lt hv
    have hl := integral_mono_ae (hf.mono_set inter_subset_left) (integrableOn_const
      (C:=ε) hu.ne) ((ae_restrict_mem ((measurable_cap x n r).inter hp)).mono
        (fun y hy => hg y hy.2))
    rw [setIntegral_const,smul_eq_mul] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right
      (measureReal_mono (inter_subset_left.trans hs) measure_ball_lt_top.ne) he)
  have h2 : (∫ y in S ∩ Pᶜ, ‖u y-c‖) ≤ volume.real (S ∩ Pᶜ) * (M+‖c‖) := by
    have hu : volume (S ∩ Pᶜ) < ∞ := (measure_mono inter_subset_left).trans_lt hv
    rw [← smul_eq_mul,← setIntegral_const]
    exact integral_mono_ae (hf.mono_set inter_subset_left) (integrableOn_const hu.ne)
      ((ae_restrict_of_ae hb).mono fun y hy => (norm_sub_le _ _).trans (add_le_add_left hy _))
  have hs' : (S ∩ P) ∪ (S ∩ Pᶜ) = S := by rw [← inter_union_distrib_left,union_compl_self,inter_univ]
  have heq := setIntegral_union (μ:=volume)
    (show Disjoint (S ∩ P) (S ∩ Pᶜ) from disjoint_left.mpr fun _ h g => g.2 h.2)
    ((measurable_cap _ _ _).inter hp.compl)
    (hf.mono_set inter_subset_left) (hf.mono_set inter_subset_left)
  rw [hs'] at heq
  exact heq.le.trans (add_le_add h1 h2)

#print axioms cap_split

end NonLocalLib.Kernel.Slicing
