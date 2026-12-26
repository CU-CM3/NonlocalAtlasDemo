module

public import NonLocalLib.Application.F5SlabPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, weighted radial difference quotients
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def marked (g f : X → ℝ) (z : X) := g z * f z

theorem mark_weight (hg : ContDiff ℝ 1 g) (hf : WeightFn f)
    (hs : ∀ y ∉ closedBall x r, f y = 0) : WeightFn (marked g f) :=
  weight_supported (hg.mul hf.smooth) (fun y hy => by rw [marked,hs _ hy,mul_zero])

theorem mark_r (hg : ContDiff ℝ 1 g) (x : X) (hr : 0 < r) :
    WeightFn (marked g (radial x r)) :=
  mark_weight hg (radial_weight _ hr) (fun _ hy => radial_out hr hy)

theorem mark_s (hg : ContDiff ℝ 1 g) (x : X) (hr : 0 < r) :
    WeightFn (marked g (spread x r)) :=
  mark_weight hg (spread_weight _ hr) (fun _ hy => spread_out hr hy)

theorem mark_t (hg : ContDiff ℝ 1 g) (x : X) (hr : 0 < r) :
    WeightFn (marked g (rate x r)) := by
  refine mark_weight hg (rate_weight _ hr) (x:=x) (r:=r) ?_
  intro y hy
  simp [rate,radial_out hr hy,spread_out hr hy]

theorem weighted_quotient (hg : Continuous g) (x : X) (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] r, ∀ y : X,
    |(t-r)⁻¹*(marked g (radial x t) y - marked g (radial x r) y) -
      r⁻¹ * marked g (spread x r) y| ≤ ε := by
  obtain ⟨L,hL⟩ := (isCompact_closedBall x (2*r)).exists_bound_of_continuousOn hg.continuousOn
  filter_upwards [uniform_quotient x hr (div_pos hε
    (show 0 < |L|+1 by positivity)),mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show r < 2*r by linarith)),mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with t ht h h'
  intro y
  by_cases hy : y ∈ closedBall x (2*r)
  · have he : (t-r)⁻¹*(marked g (radial x t) y - marked g (radial x r) y) -
        r⁻¹ * marked g (spread x r) y =
        g y * ((t-r)⁻¹*(radial x t y - radial x r y) - radialRate x r y) := by
      simp only [marked,radialRate,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he,abs_mul]
    have hl : |g y| ≤ |L| + 1 := ((hL y hy).trans (le_abs_self L)).trans (by linarith)
    exact (mul_le_mul hl (ht y) (abs_nonneg _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hi : y ∉ closedBall x r := fun hh => hy (closedBall_subset_closedBall (by linarith) hh)
  have hj : y ∉ closedBall x t := fun hh => hy (closedBall_subset_closedBall (le_of_lt h) hh)
  simp [marked,radial_out h' hj,radial_out hr hi,spread_out hr hi,hε.le]

end NonLocalLib.Application.F5.ClassicalArea
