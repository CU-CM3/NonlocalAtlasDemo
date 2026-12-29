module
public import NonLocalLib.Application.P19Screening
public import NonLocalLib.Kernel.DirectionalCarrier
public import NonLocalLib.Application.P19SectionBorel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Countably many Lipschitz graphs contain almost all jump heights for bounded deformations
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

theorem BD.heights (h : BD U w) (ho : IsOpen U) (he : ‖e‖ = 1)
    (hL : 0 ≤ L) (hb : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ L) :
    ∀ᵐ y : Screen e ∂volume, ∀ t ∈ chord U e y, atHeight (readLine e (cutValue U w e)) y t := by
  have hi := cut_integrable ho h.1 e
  filter_upwards [h.all_charges e,probe_points he hi] with y hy hp t ht
  obtain ⟨K,hK,s,hs,hc⟩ := hy
  obtain ⟨a,b,hy',h1,h2⟩ := rational_tube ho ht
  obtain ⟨v,hv,hh⟩ := Metric.mem_nhds_iff.mp ((tube_open ho e a b).mem_nhds hy')
  have hm : 0 < min s (v/2) := lt_min hs (half_pos hv)
  have hl : 0 ≤ fieldCost e K L := by
    have := hatCost_nonneg
    unfold fieldCost
    positivity
  refine ⟨a,b,_,_,h1,h2,hm,hl,hp.1,fun c r hr hr' =>
    ⟨probe_readings he hi c r,hp.2 c r,?_⟩⟩
  have hsub := (closedBall_subset_ball (lt_of_le_of_lt (min_le_right s (v/2))
    (half_lt_self hv))).trans hh
  exact screening_probe ho h.1 he hL hb hr hr' hsub
    (fun p u hu hu' => hc p u hu (hu'.trans (min_le_left _ _)))

-- claim: P19-t6-4@2
/-- A countable family of global Lipschitz graphs captures every genuine
scalar jump on almost every section in this direction. The essential bound
is needed in the mixed derivative estimate. -/
theorem BD.jump_graphs (h : BD U w) (ho : IsOpen U) (he : ‖e‖ = 1)
    (hL : 0 ≤ L) (hb : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ L) (F : SectionsFor U w e) :
    ∃ (G : ℕ → Screen e → ℝ) (C : ℕ → ℝ≥0), (∀ i, LipschitzWith (C i) (G i)) ∧
      ∀ᵐ y : Screen e ∂volume,
      ∀ t ∈ jumps (chord U e y) (fun s => ⟪w (point e y s),e⟫), ∃ i, G i y = t := by
  obtain ⟨G,C,hG,hg⟩ := height_graphs (readLine e (cutValue U w e))
  refine ⟨G,C,hG,?_⟩
  filter_upwards [h.heights ho he hL hb,F.law] with y hy hf t ht
  have heq : ∀ᵐ s ∂volume, s ∈ chord U e y →
      ⟪w (point e y s),e⟫ = readLine e (cutValue U w e) y s :=
    Eventually.of_forall fun s hs => (indicator_of_mem (show point e y s ∈ U from hs) (fun x => ⟪w x,e⟫)).symm
  exact hg _ _ (hy t ht.1) ((hf.1.detect heq ht.1).mpr ht)

#print axioms BD.heights
open BD in
#print axioms jump_graphs

end NonLocalLib.Application.P19.BoundedDeformation
