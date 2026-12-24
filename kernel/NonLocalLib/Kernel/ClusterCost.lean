module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stability of nearest-center quantization

Computations are carried out on any coupling of the two distributions.
L² estimates apply simultaneously to all configurations, including ones
with repeated coordinates or changes of the nearest-center assignment.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.ClusterCost
open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace

variable {E I Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [Nonempty I]
    [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    {X Y : Ω → E}

def nearest (z : I → E) (x : E) := infDist x (range z)

def cost (μ : Measure E) (z : I → E) := ∫ x, nearest z x ^ 2 ∂μ

omit [MeasurableSpace E] [BorelSpace E] in
theorem hit (z : I → E) (x : E) : ∃ i, nearest z x = dist x (z i) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => dist x (z j)) Finset.univ_nonempty
  refine ⟨i,le_antisymm (infDist_le_dist_of_mem (mem_range_self i)) ?_⟩
  apply (le_infDist (range_nonempty z)).mpr
  rintro _ ⟨j,rfl⟩
  exact hi j (Finset.mem_univ _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem movement (z w : I → E) (x y : E) :
    |nearest z x - nearest w y| ≤ dist x y + dist z w := by
  obtain ⟨i,hi⟩ := hit z x
  obtain ⟨j,hj⟩ := hit w y
  have h1 : nearest z x ≤ dist x (z j) := infDist_le_dist_of_mem (mem_range_self _)
  have h2 : nearest w y ≤ dist y (w i) := infDist_le_dist_of_mem (mem_range_self _)
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [hj,h1,dist_triangle4_right x (z j) y (w j),dist_le_pi_dist z w j]
  · have h := dist_triangle4_right y (w i) x (z i)
    rw [dist_comm y x, dist_comm (w i) (z i)] at h
    linarith only [hi,h2,h,dist_le_pi_dist z w i]

omit [MeasurableSpace E] [BorelSpace E] [Fintype I] in
theorem square_integrable (h : MemLp X 2 π) (z : I → E) :
    MemLp (nearest z ∘ X) 2 π := by
  let i := Classical.arbitrary I
  have he : MemLp (fun ω => X ω - z i) 2 π := h.sub (memLp_const _)
  refine he.mono ((continuous_infDist_pt (range z)).comp_aestronglyMeasurable
    h.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun ω => ?_
  change ‖infDist (X ω) (range z)‖ ≤ ‖X ω - z i‖
  rw [Real.norm_of_nonneg infDist_nonneg, ← dist_eq_norm]
  exact infDist_le_dist_of_mem (mem_range_self _)

omit [Fintype I] in
theorem root_cost {μ : Measure E} (h : MemLp X 2 π) (hx : MeasurePreserving X π μ)
    (z : I → E) :
    Real.sqrt (cost μ z) = ‖(square_integrable h z).toLp _‖ := by
  let r := (square_integrable h z).toLp _
  have he : cost μ z = ‖r‖^2 := by
    rw [cost, ← hx.map_eq, integral_map hx.measurable.aemeasurable,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    · apply integral_congr_ae
      filter_upwards [(square_integrable h z).coeFn_toLp] with ω hω
      rw [Real.inner_apply]
      change _ = r ω * r ω
      rw [show r ω = nearest z (X ω) from hω, sq]
    · exact ((continuous_infDist_pt (range z)).pow 2).aestronglyMeasurable
  rw [he, Real.sqrt_sq (norm_nonneg _)]

theorem perturb (hx : MemLp X 2 π) (hy : MemLp Y 2 π) {μ ν : Measure E}
    (mx : MeasurePreserving X π μ) (my : MeasurePreserving Y π ν) (z w : I → E) :
    |Real.sqrt (cost μ z) - Real.sqrt (cost ν w)| ≤
      ‖(hx.sub hy).toLp _‖ + dist z w := by
  rw [root_cost hx mx, root_cost hy my]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  let h1 := square_integrable hx z
  let h2 := square_integrable hy w
  have hd := hx.sub hy
  have ha : MemLp (fun ω => ‖(X-Y) ω‖) 2 π := hd.norm
  have hb : MemLp (fun _ => dist z w) 2 π := memLp_const _
  have hn : ‖ha.toLp _‖ = ‖hd.toLp _‖ := by
    apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le <;>
      filter_upwards [ha.coeFn_toLp, hd.coeFn_toLp] with ω hω hω' <;>
      rw [hω,hω',norm_norm]
  have hc : ‖hb.toLp _‖ = dist z w := by
    have h : hb.toLp _ = Lp.const 2 π (dist z w) := rfl
    rw [h, Lp.norm_const] <;> simp
  rw [← hn, ← hc]
  apply le_trans _ (norm_add_le _ _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (h1.toLp _) (h2.toLp _), Lp.coeFn_add (ha.toLp _) (hb.toLp _),
    h1.coeFn_toLp,h2.coeFn_toLp,ha.coeFn_toLp,hb.coeFn_toLp] with ω hs ht h h' hω hω'
  rw [hs,ht,Pi.sub_apply,Pi.add_apply,h,h',hω,hω',Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity), Pi.sub_apply, ← dist_eq_norm]
  exact movement z w (X ω) (Y ω)

end NonLocalLib.Kernel.ClusterCost
