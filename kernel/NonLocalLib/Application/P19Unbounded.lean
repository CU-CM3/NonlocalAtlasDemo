module
public import NonLocalLib.Application.P19Response
public import NonLocalLib.Kernel.LevelGraphs
public import NonLocalLib.Kernel.LineBudgets
public import NonLocalLib.Kernel.DirectionalCarrier
public import NonLocalLib.Application.P19SectionBorel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Controlling every axial window without a pointwise bound on the displacement
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}

variable {g : Screen e → ℝ} {a b c s t M K L : ℝ} {y z : Screen e}


theorem BD.unbounded_levels (h : BD U w) (ho : IsOpen U) (he : ‖e‖ = 1)
    (F : SectionsFor U w e) :
    ∀ᵐ y : Screen e ∂volume, ∀ t ∈ chord U e y, atLevel (readLine e (cutValue U w e)) y t := by
  have hi := cut_integrable ho h.1 e
  have heq : ∀ x ∈ U, ⟪w x,e⟫ = cutValue U w e x :=
    fun x hx => (indicator_of_mem hx (fun y => ⟪w y,e⟫)).symm
  have hm := ae_all_iff.mpr fun a : ℚ => ae_all_iff.mpr fun b : ℚ =>
    line_budget he F hi heq (a:ℝ) (b:ℝ)
  obtain ⟨H,hH,hH'⟩ := hat_deriv_bound
  filter_upwards [h.both_charges e,probe_points he hi,hm] with y hy hp hm' t ht
  obtain ⟨K,hK,s,hs,hc⟩ := hy
  obtain ⟨a,b,hy',h1,h2⟩ := rational_tube ho ht
  obtain ⟨L,hL,u,hu,hb⟩ := hm' a b
  obtain ⟨v,hv,hh⟩ := Metric.mem_nhds_iff.mp ((tube_open ho e a b).mem_nhds hy')
  let S := min (min s u) (v/2)
  have hS : 0 < S := lt_min (lt_min hs hu) (half_pos hv)
  have hsub : closedBall y S ⊆ tube U e a b :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hv))).trans hh
  have htS : S ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have huS : S ≤ u := (min_le_left _ _).trans (min_le_right _ _)
  have hc' : ∀ p q, mixedCost U w e p q y S (K*‖p‖*‖q‖) :=
    fun p q t' ht' hts => hc p q t' ht' (hts.trans htS)
  let D := 2 * (2 * NonLocalLib.Kernel.Slicing.rate (Screen e) K) +
    2 * NonLocalLib.Kernel.Slicing.rate (Screen e) (K*H)
  have hD : 0 ≤ D := by
    have := NonLocalLib.Kernel.Slicing.rate_nonneg (Screen e) hK
    have := NonLocalLib.Kernel.Slicing.rate_nonneg (Screen e) (mul_nonneg hK hH)
    unfold D
    positivity
  refine ⟨a,b,S,D+L,h1,h2,hS,add_nonneg hD hL,hp.1,fun c R hr hr' =>
    ⟨probe_readings he hi c R,hp.2 c R,fun r hv hs' hR => ?_⟩⟩
  have hf := flat_of_flow (x:=y) (K:=2*NonLocalLib.Kernel.Slicing.rate (Screen e) K)
    (probe_readings he hi c R) hv hs' hR (mul_nonneg hK hH)
    (fun p => ⟨_,response_integrable he (cut_integrable ho h.1 p.val) _ hr,
      response_flow ho h.1 he hr hr' hH hH' hsub hc' p,
      smooth_residual ho h.1 he hr hr' hsub hc' hv hs' p⟩)
  obtain ⟨A,hA⟩ := hf
  exact ⟨⟨A,fun z hz => (hA z hz).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) dist_nonneg)⟩,
    fun z hz => (hb _ huS hsub c R hr hr' _ hv hs' z hz).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) hr.le)⟩

#print axioms BD.unbounded_levels

end NonLocalLib.Application.P19.BoundedDeformation
