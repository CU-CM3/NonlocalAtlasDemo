module

public import NonLocalLib.Application.N4MeshSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density on every sufficiently fine grid in a shape-regular family
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure]


/-- A uniform version of density that applies to every sufficiently fine
triangulation in the family. No nesting is required. -/
def Dense (μ : Measure E) (s : ℝ) (Ω : Set E) (R : ℝ)
    (P : ∀ {h}, Grid Ω R h → (E → ℝ) → Prop) : Prop :=
  ∀ u, Solution μ s Ω u → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      ∀ M : Grid Ω R h, ∃ v, P M v ∧ Solution μ s Ω v ∧ size μ s (u-v) < ε

theorem dense_of_control (ho : IsOpen Ω) (hs : 0 < s) (hp : 2*s < p)
    {P : ∀ {h}, Grid Ω R h → (E → ℝ) → Prop} {D : ℝ → ℝ}
    (approx : ∀ {L B h : ℝ} {f}, ∀ M : Grid Ω R h, h ∈ Icc (0:ℝ) 1 →
      Regular L B f → Test Ω f → Sob μ s f → cthickening h (tsupport f) ⊆ Ω →
      ∃ v, P M v ∧ Solution μ s Ω v ∧ size μ s (f-v) ≤
        bound μ s p (μ.real Ω*L^2) (4*(μ.real Ω*L^2)+|D L|) h) :
    Dense μ s Ω R P := by
  intro u hu ε he
  have he' : 0 < ε/4 := by positivity
  obtain ⟨f,ht,hf,her⟩ := hu.approx _ he'
  obtain ⟨L,B,hL⟩ := ht.regular
  obtain ⟨t,ht',hin⟩ := IsCompact.exists_cthickening_subset_open ht.compact ho ht.inside
  have ha := mul_nonneg (measureReal_nonneg (μ := μ) (s := Ω)) (sq_nonneg L)
  have hb := bound_lim μ hs hp ha (show 0 ≤ 4*(μ.real Ω*L^2)+|D L| by positivity)
  obtain ⟨r,hr,hδ⟩ := Metric.eventually_nhds_iff.mp (hb.eventually (gt_mem_nhds he'))
  refine ⟨min r (min 1 t),by positivity,?_⟩
  intro h hh hd M
  obtain ⟨hl,h1,ht''⟩ := (show h < r ∧ h < 1 ∧ h < t by simpa using hd)
  obtain ⟨v,hv,hvs,hsize⟩ := approx M ⟨hh.le,h1.le⟩ hL ht hf
    ((cthickening_mono ht''.le _).trans hin)
  have hlt := hsize.trans_lt (hδ (y := h) (by rwa [Real.dist_eq,sub_zero,abs_of_pos hh]))
  exact ⟨v,hv,hvs,(size_three hu.toSob hf hvs.toSob).trans_lt (by linarith only [her,hlt])⟩

theorem constants (ho : IsOpen Ω) (hΩ : μ Ω ≠ ⊤) (hR : 0 ≤ R) (hs : 0 < s)
    (hl : s < 1/2) : Dense μ s Ω R (fun M => M.P0) := by
  apply dense_of_control (D := fun L => 2*Grid.stepC μ Ω L R) ho hs
    (show 2*s < 1 by linarith)
  intro L B h f M hh hf ht hsf hi
  exact ⟨M.step f,M.step_p0 f,M.step_result hΩ ho hR hh hs hl hf ht hsf hi⟩

#print axioms constants

end NonLocalLib.Application.N4.Conforming
