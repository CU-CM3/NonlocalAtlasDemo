module

public import NonLocalLib.Application.F5LimitInner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The slab history controls exterior curvature at a moving point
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

def outerC (n : ℕ) (s α δ M : ℝ) :=
  tailC n s α * coeff (firstC M α) δ α

def nearC (n : ℕ) (s B : ℝ) := error n s * (4*B)

variable [NeZero n]

theorem Oriented.outside (h : Oriented E F w s D d j)
    (hs : 0 < s) (ha : 0 < α) (ha' : α < s)
    (sep : Separation n s δ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hm : Rescaled E s α j) (hq : q ∈ edge E) (hx : ‖q‖ ≤ M) (hr : 1 ≤ R) :
    truncated s R F q ≤ amplitude α j * (outerC n s α δ M * R^(α-s)) := by
  have hh := (first_history ha hm hx (B:=1) le_rfl).same h.same
  rw [mul_one] at hh
  rw [h.same] at hq
  have hq' : q ∈ edge Fᶜ := by rwa [edge_other]
  have hl := firstC_two ((norm_nonneg _).trans hx) α
  have h₁ := from_history sep hδ hδ' measurableSet_ball h.measurable.compl
    (other h.minimal) h.clean.other hq' one_pos (amp_pos _ _) hl
    (by simp) hh.other
  have h₂ : Annuli Fᶜ q R (allowance (firstC M α) δ α 1 (amplitude α j)) α :=
    fun y hy => h₁ y (by linarith)
  have hb : 0 < allowance (firstC M α) δ α 1 (amplitude α j) := by
    unfold allowance
    exact div_pos (mul_pos (coeff_pos hl hδ _) (amp_pos _ _)) (by positivity)
  have h₃ := tail_lower hs ha' (by linarith : 0 < R) hb h.measurable.compl h₂
  rw [complemented,allowance,Real.one_rpow,div_one] at h₃
  unfold outerC
  linarith

theorem Oriented.near (h : Oriented E F w s D d j) (hs : 0 < s) (hs' : s < 1)
    (hB : 0 < B) (hr : 0 < r) (ht : 0 < t) (ht' : t ≤ r/4)
    (hq : ‖q‖ < 2^j) (hl : (2*amplitude α j*B)*r ≤ 1/8)
    (hc : Touch Fᶜ q e r ((2*amplitude α j*B)*r^2)) :
    -(amplitude α j * (nearC n s B * t^(1-s))) ≤ truncated s t F q := by
  have hΩ := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)
  have hpos := amp_pos α j
  have h₁ := inside hs hs' measurableSet_ball h.measurable.compl (other h.minimal)
    hΩ hr (by positivity) hl hc ht ht'
  rw [complemented] at h₁
  unfold nearC
  linarith

end NonLocalLib.Application.F5.Passage
