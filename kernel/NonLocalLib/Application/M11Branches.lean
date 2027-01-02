module

public import NonLocalLib.Application.M11Tests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, both branches for all limiting viscosities

The time derivatives are identically zero, including after multiplication
by the viscosity. Every null sequence admits an extraction with constant
chemical and graph fields. The two specified sequences need no further
extraction.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M11.Limit

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase ViscousPhase RegionField RadialMass
open AbsoluteGraph SelectionLimit PhaseTests

variable {d : ℕ} (D : Region d)

def Phase : Prop :=
  (∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc (0:ℝ) 1,
    ‖(path D ε).u t - Const (vol D) 0‖ < δ) ∧
  (∀ ε t, HasDerivAt (path D ε).u (0 : Field D) t) ∧
  ∀ ν : ℝ → ℝ, ∀ ε t, ν ε • deriv (path D ε).u t = 0

theorem phase : Phase D := by
  refine ⟨?_,fun _ t => hasDerivAt_const t _,fun _ _ _ => by simp [path,steady,flat]⟩
  intro δ hδ
  filter_upwards [(data D (fun _ _ => 0)).strong.eventually (ball_mem_nhds _ hδ)]
    with ε he
  intro t _
  have hn : dist (start D ε) (Const (vol D) 0) < δ := he
  rw [dist_eq_norm] at hn
  exact hn

structure Branch (τ : ℝ) (r : ℕ → ℝ) (s : ℝ) : Prop where
  radii : Tendsto r atTop (𝓝[>] 0)
  law : StationaryLocal D τ (Const (vol D) 0) (steady D 0 s)
  phase : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1,
    ‖(path D (r n)).u t - Const (vol D) 0‖ < δ
  fields : ∀ n t, (path D (r n)).m t = (steady D 0 s).m t ∧
    (path D (r n)).q t = (steady D 0 s).q t ∧
    (path D (r n)).dm t = (steady D 0 s).dm t

theorem branch (τ : ℝ) {r : ℕ → ℝ} {s : ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    (hs : s = 1 ∨ s = -1) (he : ∀ n, side (r n) = s) : Branch D τ r s := by
  have hz : Supports 0 s := AbsoluteGraph.zero.mpr (by rcases hs with rfl|rfl <;> norm_num)
  refine ⟨hr,steady_local D τ hz,fun δ h => hr.eventually ((phase D).1 δ h),?_⟩
  intro n t
  simp [path,steady,flat,he n]

def Branches (τ : ℝ) : Prop :=
  Branch D τ (SelectionLimit.seq 0) 1 ∧ Branch D τ (SelectionLimit.seq 1) (-1) ∧
  ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s, (s = 1 ∨ s = -1) ∧ Branch D τ (r ∘ φ) s

theorem branches (τ : ℝ) : Branches D τ := by
  refine ⟨branch D τ (seq_limit 0) (Or.inl rfl) positive_side,
    branch D τ (seq_limit 1) (Or.inr rfl) negative_side,?_⟩
  intro r hr
  obtain ⟨φ,hφ,s,hs,hf⟩ := side_extraction hr
  exact ⟨φ,hφ,s,hs,branch D τ (hr.comp hφ.tendsto_atTop) hs hf⟩

end NonLocalLib.Application.M11.Limit
