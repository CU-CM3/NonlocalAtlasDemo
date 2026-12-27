module

public import NonLocalLib.Application.F5LimitOrientation
public import NonLocalLib.Application.F5LimitSteps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence to the phase given by the graph on either side
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {u : Space n → ℝ}
variable {A : ℕ → Set (Space n)} {v : ℕ → Space n} {k : ℕ → ℕ}
variable {G : ℕ → Set (Space n)} {P Q Z : ℕ → Space n}

theorem Family.exterior (h : Family s α A v k e u)
    (hg : ∀ᶠ j in atTop, Oriented (A j) (G j) (v j) s D (C*amplitude α (k j)) (k j))
    (hp : Tendsto P atTop (𝓝 p)) (hh : Tendsto (fun j => height (v j) α (k j) (P j))
      atTop (𝓝 l))
    (hd : ‖p‖+1 < D) (hx : ⟪e,p⟫ = 0) (hl : u p < l) :
    ∀ᶠ j in atTop, P j ∉ G j := by
  let ε := (l-u p)/3
  have hε : 0 < ε := by unfold ε; linarith
  have hD : 0 < D := by linarith [norm_nonneg p]
  have h0 : Tendsto (fun j => ⟪v j,P j⟫) atTop (𝓝 0) := by
    rw [← hx]
    exact h.axes.inner hp
  have h1 := (h.cont.tendsto p).comp (h.shadow hp hx)
  have h2 := (h.small.const_mul C).eventually
    (eventually_lt_nhds (by linarith : C*0 < 1/2))
  have h3 := h0.eventually (eventually_gt_nhds (by norm_num : -(1:ℝ)/2 < 0))
  have h4 := hh.eventually (eventually_gt_nhds (show l-ε < l by linarith))
  have h5 := h1.eventually (eventually_lt_nhds (show u p < u p+ε by linarith))
  filter_upwards [hg,h2,h3,h4,h5,(hp.norm.add_const 1).eventually (eventually_lt_nhds hd),
    h.near D hD ε hε] with j hj h₂ h₃ h₄ h₅ hr near
  intro hin
  obtain ⟨b,hb,hz⟩ := along hj.measurable hj.unit hj.side (hj.clean.1 hin)
    one_pos hr (by linarith)
  rw [← hj.same] at hz
  have hl' : ‖P j+b • v j‖ ≤ D := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hb.1,h.unit,mul_one]
    exact (add_le_add le_rfl hb.2).trans hr.le
  have hy := near _ hz hl'
  rw [along_height hj.unit,along_shadow hj.unit,Real.dist_eq] at hy
  simp only [Function.comp_apply] at h₅
  unfold ε at h₄ h₅ hy
  linarith [(abs_lt.mp hy).2,div_nonneg hb.1 (amp_pos α (k j)).le]

theorem Family.sign (h : Family s α A v k e u)
    (hg : ∀ᶠ j in atTop, Oriented (A j) (G j) (v j) s D (C*amplitude α (k j)) (k j))
    (hp : Tendsto P atTop (𝓝 p)) (hh : Tendsto (fun j => height (v j) α (k j) (P j))
      atTop (𝓝 l))
    (hd : ‖p‖+1 < D) (hx : ⟪e,p⟫ = 0) (hl : l ≠ u p) :
    ∀ᶠ j in atTop, Curvature.phase (G j) (P j) = stepAt (u p) l := by
  rcases lt_or_gt_of_ne hl with hm|hm
  · have gg : ∀ᶠ j in atTop,
        Oriented (A j) ((fun i => (G i)ᶜ) j) ((-v) j) s D (C*amplitude α (k j)) (k j) :=
      hg.mono fun _ hu => hu.reverse
    have hh' : Tendsto (fun j => height ((-v) j) α (k j) (P j)) atTop (𝓝 (-l)) := by
      simpa only [Pi.neg_apply,height_neg] using hh.neg
    filter_upwards [h.flip.exterior (G:=fun i => (G i)ᶜ) gg hp hh' hd
      (by simpa using hx) (by simpa using hm)] with j hj
    have : P j ∈ G j := notMem_compl_iff.mp hj
    simp [Curvature.phase,stepAt,hm,this]
  filter_upwards [h.exterior hg hp hh hd hx hm] with j hj
  simp [Curvature.phase,stepAt,hm.not_gt,hj]

end NonLocalLib.Application.F5.Passage
