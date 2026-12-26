module

public import NonLocalLib.Application.F4ContinueRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The viscosity and ellipticity hypotheses of F4

Tests in a ball use the original data at every exterior point as in
Definition 2.2. Elliptic records the translation property and the upper
inequality of (3.7) on the class C¹,¹ at the evaluation point. These are
the only parts of Definition 3.1 used in the proof.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Viscosity
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

abbrev Operator (n : ℕ) := (Space n → ℝ) → Space n → ℝ

variable {n : ℕ} {u v q W k f g : Space n → ℝ} {K : Set (Space n → ℝ)}
  {a x : Space n} {Ω : Set (Space n)} {I : Operator n} {r : ℝ}
local notation "X" => Space n

structure Elliptic (I : Operator n) (K : Set (X → ℝ)) : Prop where
  translate : ∀ u : X → ℝ, Datum u → ∀ x, QuadAt u x → I u x = I (difference u x) 0
  upper : ∀ u v : X → ℝ, Datum u → Datum v → QuadAt u 0 → QuadAt v 0 →
    I u 0 - I v 0 ≤ plus K (u-v) 0

def patch (u q : X → ℝ) (x : X) (r : ℝ) (y : X) :=
  if dist y x < r then q y else u y

def UpperTests (I : Operator n) (u f : X → ℝ) (Ω : Set X) :=
  ∀ x ∈ Ω, ∀ r > (0:ℝ), closedBall x r ⊆ Ω → ∀ q : X → ℝ,
    ContDiffOn ℝ 2 q (closedBall x r) → q x = u x →
      (∀ y, dist y x < r → y ≠ x → u y < q y) → f x ≤ I (patch u q x r) x

def LowerTests (I : Operator n) (u f : X → ℝ) (Ω : Set X) :=
  ∀ x ∈ Ω, ∀ r > (0:ℝ), closedBall x r ⊆ Ω → ∀ q : X → ℝ,
    ContDiffOn ℝ 2 q (closedBall x r) → q x = u x →
      (∀ y, dist y x < r → y ≠ x → q y < u y) → I (patch u q x r) x ≤ f x

structure Above (q u : X → ℝ) (x : X) : Prop where
  data : Datum q
  smooth : ContDiffAt ℝ 2 q x
  equal : q x = u x
  global : ∀ y, u y ≤ q y
  strict : ∀ᶠ y in 𝓝 x, y ≠ x → u y < q y

theorem patch_smooth (h : ContDiffOn ℝ 2 q (closedBall x r)) (hr : 0 < r) (u : X → ℝ) :
    ContDiffAt ℝ 2 (patch u q x r) x := by
  refine (h.contDiffAt (closedBall_mem_nhds _ hr)).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact ite_eq_left (mem_ball.mp hy)

theorem patch_data (hu : Datum u) (h : ContDiffOn ℝ 2 q (closedBall x r)) :
    Datum (patch u q x r) := by
  have hh := h.continuousOn.mono (show ball x r ⊆ closedBall x r from ball_subset_closedBall)
  have hm : Measurable ((ball x r).indicator q) :=
    hh.measurable_piecewise continuousOn_const measurableSet_ball
  have he : patch u q x r = fun y => (ball x r).indicator q y + (ball x r)ᶜ.indicator u y := by
    funext y
    by_cases hy : dist y x < r <;> simp [patch,indicator,hy,mem_ball]
  refine ⟨by rw [he]; exact hm.add (hu.meas.indicator measurableSet_ball.compl),?_⟩
  obtain ⟨B,hB,hb⟩ := hu.finite
  obtain ⟨D,hD⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn h.continuousOn
  refine ⟨max D B,lt_of_lt_of_le hB (le_max_right _ _),fun y => ?_⟩
  unfold patch
  split
  next hy =>
    rw [← Real.norm_eq_abs]
    exact (hD _ (mem_closedBall.mpr hy.le)).trans (le_max_left _ _)
  exact (hb _).trans (le_max_right _ _)

theorem patch_above (hu : Datum u) (h : ContDiffOn ℝ 2 q (closedBall x r)) (hr : 0 < r)
    (he : q x = u x) (ht : ∀ y, dist y x < r → y ≠ x → u y < q y) :
    Above (patch u q x r) u x := by
  refine ⟨patch_data hu h,patch_smooth h hr _,by simp [patch,hr,he],?_,?_⟩
  · intro y
    by_cases hy : y=x
    · simp [hy,patch,hr,he]
    unfold patch
    split
    next hz => exact (ht y hz hy).le
    exact le_rfl
  filter_upwards [ball_mem_nhds x hr] with y hy
  rw [patch,ite_eq_left (mem_ball.mp hy)]
  exact ht y hy

theorem elliptic_test (hi : Elliptic I K) (hu : Datum u) (hv : Datum v)
    (hu' : ContDiffAt ℝ 2 u a) (hv' : ContDiffAt ℝ 2 v x) :
    I u a - I v x ≤ plus K (difference u a - difference v x) 0 := by
  rw [hi.translate u hu a (quad_of_smooth hu'),hi.translate v hv x (quad_of_smooth hv')]
  exact hi.upper _ _ (hu.shift a) (hv.shift x) (quad_of_smooth (shifted_smooth hu'))
    (quad_of_smooth (shifted_smooth hv'))

#print axioms elliptic_test

end NonLocalLib.Application.F4.Viscosity
