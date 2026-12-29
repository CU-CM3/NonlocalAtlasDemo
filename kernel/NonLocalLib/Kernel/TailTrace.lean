module
public import NonLocalLib.Kernel.CropLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small mean tails allow removal of the height truncation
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

theorem extend_crop_trace (he : ‖e‖ = 1) (hi : Integrable v volume) (hg : Integrable G volume)
    (ho : IsOpen A) (hx : point e z t ∈ A)
    (hb : ∀ᵐ x ∂volume, x ∈ A → ‖v x‖ ≤ G (screenMap e x))
    (hz : Tendsto (fun r => (∫ x in screenBox e z t r, ‖G (screenMap e x)-G z‖) /
      volume.real (ball (point e z t) r)) (𝓝[>] (0:ℝ)) (𝓝 0))
    {m : ℕ} (hm : G z ≤ m) {c : ℝ} (ht : capTrace (crop m ∘ v) (point e z t) n c) :
    capTrace v (point e z t) n c := by
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hlim := Tendsto.add ht hz
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=(0:ℝ))) hlim ?_ ?_
  · exact Eventually.of_forall fun r => div_nonneg (integral_nonneg fun _ => norm_nonneg _)
      measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hR)] with r hr hr'
  have hr₁ : 0 < r := hr
  let S := capRegion (point e z t) n r
  let f := fun x => ‖G (screenMap e x)-G z‖
  have h1 : S ⊆ A := inter_subset_left.trans ((ball_subset_ball (le_of_lt hr')).trans hsub)
  have h2 : S ⊆ screenBox e z t r := inter_subset_left.trans (ball_screenBox he z t r)
  have hh : IntegrableOn f (screenBox e z t r) :=
    (box_average he ((hg.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne :
      IntegrableOn (fun _ : Screen e => G z) (closedBall z r))).norm) t hr₁).1
  have hq := hh.mono_set h2
  have hc := cap_integrable (crop_integrable hi m) (point e z t) n c r
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  apply le_trans _ (add_le_add le_rfl (setIntegral_mono_set hh
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ h => h2 h)))
  rw [← integral_add hc hq]
  apply integral_mono_ae (cap_integrable hi _ _ _ _) (hc.add hq)
  filter_upwards [ae_restrict_of_ae hb,ae_restrict_mem (measurable_cap _ _ _)] with x hb' hx'
  exact (norm_sub_le_norm_sub_add_norm_sub (v x) (crop m (v x)) c).trans
    ((add_le_add (crop_cost m (hb' (h1 hx')) hm) le_rfl).trans_eq (add_comm _ _))

#print axioms extend_crop_trace

end NonLocalLib.Kernel.Slicing
