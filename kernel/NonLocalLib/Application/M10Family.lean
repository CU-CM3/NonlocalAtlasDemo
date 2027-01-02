module

public import NonLocalLib.Application.M10Local
public import NonLocalLib.Kernel.PhaseTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M10, a full positive-parameter family with unique nonlocal triples

The initial means have size exactly ε and lie in the fixed compact
interval [-1,1] for ε below one. Every graph selection at positive
radius gives the same initial chemical potential.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M10.Flow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase TorusFields AbsoluteGraph RadialMass

variable {d : ℕ}

open SelectionLimit PhaseTests

def start (d : ℕ) (ε : ℝ) := Const (prob d) (state ε)
def path (d : ℕ) (ε : ℝ) := steady d (state ε) (side ε)

structure Data (d : ℕ) (ρ : ℝ → ℝ → ℝ) : Prop where
  interior : Icc (-1) 1 ⊆ interior {r : ℝ | ∃ s, Supports r s}
  h1 : (grad d).test (Const (prob d) 0) 0
  initial : ∀ ε, 0 < ε → Initial (bond d ρ ε) (start d ε)
  bound : ∀ ε ∈ Ioo 0 1, Uniform (bond d ρ ε) (start d ε)
  solution : ∀ ε, 0 < ε → Solution (bond d ρ ε) (start d ε) (path d ε)
  unique : ∀ ε, 0 < ε → ∀ c, Solution (bond d ρ ε) (start d ε) c → Same c (path d ε)
  trace : Tendsto (start d) (𝓝[>] 0) (𝓝 (Const (prob d) 0))
  limit : ∀ L : Field d →L[ℝ] ℝ,
    Tendsto (fun ε => L (start d ε)) (𝓝[>] 0) (𝓝 (L (Const (prob d) 0)))

theorem start_limit (d : ℕ) : Tendsto (start d) (𝓝[>] 0) (𝓝 (Const (prob d) 0)) := by
  have he : Continuous (Const (prob d)) := by
    rw [show Const (prob d) = fun r : ℝ => r • Const (prob d) 1 from
      funext fun _ => const_smul _ _]
    exact continuous_id.smul continuous_const
  exact (he.tendsto 0).comp state_limit

theorem data {ρ : ℝ → ℝ → ℝ} (hρ : Normal d ρ) : Data d ρ := by
  refine ⟨by rw [full_domain,interior_univ]; exact subset_univ _,grad_const 0,
    fun _ _ => init_const _ _,fun ε h => uniform_const _ ((state_norm h.1).le.trans h.2.le),
    fun ε he => steady_solution _ ((forced he).mpr rfl),?_,start_limit d,
    fun L => L.continuous.continuousAt.tendsto.comp (start_limit d)⟩
  exact fun ε he _ h => single (hρ.positive he) ((forced he).mpr rfl)
    (fun _ => (forced he).mp) h

theorem strong_data (d : ℕ) (ρ : ℝ → ℝ → ℝ) :
    (∀ ε ∈ Ioo 0 1, EveryPotential (bond d ρ ε) (start d ε)) ∧
    ∀ ε, Strong (path d ε) := by
  exact ⟨fun ε h => every_const _ ((state_norm h.1).le.trans h.2.le)
    ((forced h.1).mpr rfl) (fun _ => (forced h.1).mp),fun _ => strong_steady _ _ _⟩

def limitPhase (d : ℕ) := Const (prob d) 0

structure PhaseConvergence (d : ℕ) : Prop where
  uniform : ∀ ε, 0 < ε → ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(path d ε).u t - limitPhase d‖ = ε
  h1 : Tendsto (fun ε => line 2 ((start d ε,0) : Jet d)) (𝓝[>] 0)
    (𝓝 (line 2 ((limitPhase d,0) : Jet d)))
  sup : Tendsto (fun ε => line ∞ (start d ε)) (𝓝[>] 0) (𝓝 (line ∞ (limitPhase d)))
  derivative : ∀ ε t, HasDerivAt (path d ε).u (0 : Field d) t

theorem phase_limit (d : ℕ) : PhaseConvergence d := by
  refine ⟨?_,?_,(line ∞).continuous.continuousAt.tendsto.comp (start_limit d),?_⟩
  · intro ε h t _
    change ‖Const (prob d) (state ε) - Const (prob d) 0‖ = _
    rw [constant_diff,sub_zero,state_norm h]
  · exact (line 2).continuous.continuousAt.tendsto.comp
      ((start_limit d).prodMk_nhds tendsto_const_nhds)
  exact fun _ t => hasDerivAt_const t _

end NonLocalLib.Application.M10.Flow
