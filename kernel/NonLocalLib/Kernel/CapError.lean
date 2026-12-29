module
public import NonLocalLib.Kernel.TraceThin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error bounds from half-ball traces and comparison on an interior ball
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

variable {b : F} {m y z : E} {a t : ℝ}

def capError (u : E → F) (x n : E) (c : F) (r : ℝ) : ℝ :=
  ∫ y in capRegion x n r, ‖u y - c‖

def capBound (u : E → F) (x n : E) (c : F) (a t : ℝ) : Prop :=
  ∀ q : ℚ, (0:ℝ) < q → (q:ℝ) < t → capError u x n c q ≤ a * (q:ℝ)^finrank ℝ E

theorem capTrace.small (h : capTrace u x n c) (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), capError u x n c r ≤ a * r^finrank ℝ E := by
  have hv := unit_ball_positive E
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds (div_pos ha hv))] with r hr hl
  have hr' : 0 < r := hr
  rw [ball_scaling x hr'] at hl
  apply ((div_lt_iff₀ (mul_pos (pow_pos hr' _) hv)).mp hl).le.trans_eq
  field_simp

theorem capTrace.bounds (h : capTrace u x n c) (ha : 0 < a) :
    ∃ t : ℚ, (0:ℝ) < t ∧ capBound u x n c a t := by
  obtain ⟨t,ht,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.small ha)
  obtain ⟨s,hs,hl⟩ := exists_rat_btwn ht
  exact ⟨s,hs,fun _ hq hu => hb ⟨hq,hu.trans hl⟩⟩

theorem cap_integrable (hi : Integrable u volume) (x n : E) (c : F) (r : ℝ) :
    IntegrableOn (fun y => ‖u y - c‖) (capRegion x n r) := by
  have hf : volume (capRegion x n r) < ∞ := (measure_mono
    (show capRegion x n r ⊆ ball x r from inter_subset_left)).trans_lt measure_ball_lt_top
  exact (hi.integrableOn.sub (integrableOn_const hf.ne)).norm

theorem cap_le_both (hi : Integrable u volume)
    (hx : ball z t ⊆ capRegion x n r) (hy : ball z t ⊆ capRegion y m r) (ht : 0 < t) :
    t^finrank ℝ E * volume.real (ball (0:E) 1) * ‖c-b‖ ≤
      capError u x n c r + capError u y m b r := by
  have hc := cap_integrable hi x n c r
  have hb := cap_integrable hi y m b r
  have h : (∫ _ in ball z t, ‖c-b‖) ≤
      ∫ s in ball z t, ‖u s-c‖ + ‖u s-b‖ := by
    refine integral_mono (integrableOn_const measure_ball_lt_top.ne)
      ((hc.mono_set hx).add (hb.mono_set hy)) (fun s => ?_)
    change ‖c-b‖ ≤ ‖u s-c‖ + ‖u s-b‖
    rw [norm_sub_rev (u s) c]
    exact norm_sub_le_norm_sub_add_norm_sub c (u s) b
  rw [setIntegral_const,smul_eq_mul,ball_scaling z ht,
    integral_add (hc.mono_set hx) (hb.mono_set hy)] at h
  exact h.trans (add_le_add (setIntegral_mono_set hc (Eventually.of_forall fun _ =>
    norm_nonneg _) (Eventually.of_forall hx)) (setIntegral_mono_set hb (Eventually.of_forall
      fun _ => norm_nonneg _) (Eventually.of_forall hy)))

#print axioms capTrace.small
#print axioms capTrace.bounds
#print axioms cap_integrable
#print axioms cap_le_both

end NonLocalLib.Kernel.Slicing
