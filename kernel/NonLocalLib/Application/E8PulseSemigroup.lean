module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseExtension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Strong continuity and composition on the entire energy dual
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

variable {x y p q : X} {u w : ℝ → X} {g f : H}

variable {S : ℝ → X → X}

/-- The extension agrees with all square-integrable density solutions.
For arbitrary data its meaning is the continuous limit of these solutions. -/
structure Semiflow (J : X →L[ℝ] H) (S : ℝ → X → X) : Prop where
  start : ∀ x, S 0 x = x
  bound : ∀ t ≥ 0, ∀ x y, dist (S t x) (S t y) ≤ dist x y
  compose : ∀ a ≥ 0, ∀ b ≥ 0, ∀ x, S (b+a) x = S b (S a x)
  time : ∀ x T, 0 < T → ContinuousOn (fun t => S t x) (Icc 0 T)
  agrees : ∀ {T x u}, Solution J T x u → ∀ t ∈ Icc 0 T, S t x = u t

theorem Near.unique {z : X} (hy : Near J a x y) (hz : Near J a x z)
    (hj : Realizes α c J) (ha : 0 ≤ a) : y = z := by
  have h := hy.compare hz hj ha
  rw [dist_self] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

theorem Near.chain {z : X} (hy : Near J a x y) (hz : Near J b y z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : Near J (b+a) x z := by
  intro T q v hv h
  have h₁ := hy T q v hv ⟨ha,by linarith [h.2]⟩
  have h₂ := hz b (v a) _ (hv.restart ha hb h.2) ⟨hb,le_rfl⟩
  exact h₂.trans h₁

theorem time_continuity (hj : Realizes α c J) (hS : ∀ a x, Near J a x (S a x))
    (x : X) (T : ℝ) (ht : 0 < T) : ContinuousOn (fun t => S t x) (Icc 0 T) := by
  obtain ⟨z,w,hz,hw⟩ := approximate hj ht x
  have h : TendstoUniformlyOn w (fun t => S t x) atTop (Icc 0 T) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp hz ε he] with n hn t ht'
    rw [dist_comm] at hn
    exact (hS t x _ _ _ (hw n) ht').trans_lt hn
  apply h.continuousOn
  apply Filter.Eventually.frequently
  filter_upwards with n
  obtain ⟨_,v,_,hv,_,_⟩ := hw n
  have he := hv.translate ht.le (h := 0) (by simp) (by simp)
  simpa only [add_zero,uIcc_of_le ht.le] using he.continuousOn

theorem semigroup (hj : Realizes α c J) : ∃ S, Semiflow J S := by
  choose S hS using extend_one hj
  refine ⟨S,?_,fun t h x y => (hS t x).compare (hS t y) hj h,?_,time_continuity hj hS,?_⟩
  · intro x
    apply (hS 0 x).unique _ hj le_rfl
    intro T z w hw _
    rw [hw.1]
  · intro a ha b hb x
    exact (hS (b+a) x).unique ((hS a x).chain (hS b (S a x)) ha hb) hj (add_nonneg hb ha)
  · intro T x u hu t ht
    have h := hS t x _ _ _ hu ht
    rw [dist_self] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

#print axioms semigroup

end NonLocalLib.Application.E8.Pulse
