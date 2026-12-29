module
public import NonLocalLib.Kernel.TraceThin
public import NonLocalLib.Kernel.BorelSides
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# On almost every transverse line a scalar essential trace agrees with the ambient mean trace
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

open NonLocalLib.Kernel.SliceLimit (rightSide leftSide)

def sideAt (σ t : ℝ) := if σ = 1 then rightSide t else leftSide t

theorem side_event {t : ℝ} {Q : ℝ → Prop}
    (hσ : σ = 1 ∨ σ = -1) (h : ∀ᶠ s in sideAt σ t, Q s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ s : ℝ ∂volume, 0 < σ*(s-t) → σ*(s-t) < δ → Q s := by
  rcases hσ with rfl|rfl
  · rw [sideAt,ite_eq_left rfl,right_detect] at h
    obtain ⟨a,ha,hh⟩ := h
    refine ⟨a-t,sub_pos.mpr ha,?_⟩
    filter_upwards [hh] with s hs hu hv
    exact hs ⟨by linarith,by linarith⟩
  rw [sideAt,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1),left_detect] at h
  obtain ⟨a,ha,hh⟩ := h
  refine ⟨t-a,sub_pos.mpr ha,?_⟩
  filter_upwards [hh] with s hs hu hv
  exact hs ⟨by linarith,by linarith⟩

/-- Uniform in the point on the graph, choice of unit normal and
ambient trace. Either side can be used. -/
def AgreesAt (u : E → F) (g : F → ℝ) (e : E) (σ : ℝ) (z : Screen e) (t : ℝ) :=
  ∀ n : E, ‖n‖ = 1 → 0 < σ * ⟪n,e⟫ → ∀ c l, capTrace u (point e z t) n c →
    Tendsto (fun s => g (u (point e z s))) (sideAt σ t) (𝓝 l) → l = g c

theorem graph_agreement (he : ‖e‖ = 1) (hg : graphControl J e L) (hL : 0 < L)
    (hσ : σ = 1 ∨ σ = -1) (g : F → ℝ) (hl : ∀ a b, |g a - g b| ≤ ‖a-b‖)
    (ho : IsOpen D) (hi : IntegrableOn u D) :
    ∀ᵐ z : Screen e ∂volume, ∀ t : ℝ, point e z t ∈ J → point e z t ∈ D →
      AgreesAt u g e σ z t := by
  have hup := ae_all_iff.mpr fun a : ℚ =>
    nonthin_almost he hg hL hσ {x | (a:ℝ) < g (u x)}
  have hdown := ae_all_iff.mpr fun a : ℚ =>
    nonthin_almost he hg hL hσ {x | g (u x) < a}
  filter_upwards [hup,hdown] with z hp hm t ht hx n hn hq c l hc hf
  rcases lt_trichotomy l (g c) with h|h|h
  · obtain ⟨a,ha,hb⟩ := exists_rat_btwn h
    have hh := side_event hσ (hf.eventually (gt_mem_nhds ha))
    exfalso
    apply hm a t ht n hn hq hh
    apply hc.thin ho hx hi (sub_pos.mpr hb)
    intro y hy
    have hy' : g (u y) < a := hy
    linarith [(abs_le.mp (hl (u y) c)).1]
  · exact h
  obtain ⟨a,ha,hb⟩ := exists_rat_btwn h
  have hh := side_event hσ (hf.eventually (lt_mem_nhds hb))
  exfalso
  apply hp a t ht n hn hq hh
  apply hc.thin ho hx hi (sub_pos.mpr ha)
  intro y hy
  have hy' : (a:ℝ) < g (u y) := hy
  linarith [(abs_le.mp (hl (u y) c)).2]

#print axioms side_event
#print axioms graph_agreement

end NonLocalLib.Kernel.Slicing
