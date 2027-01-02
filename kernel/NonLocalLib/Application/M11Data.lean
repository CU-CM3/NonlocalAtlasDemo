module

public import NonLocalLib.Application.M11Unique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, bounds (3.17)–(3.20), trace and viscosity

Use the graph norm of the paper with its factor of two on the energy.
The forcing is zero even in the case of vanishing viscosity.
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

def start (ε : ℝ) := Const (vol D) (state ε)
def path (ε : ℝ) := steady D (state ε) (side ε)

def Eligible (u : Field D) : Prop :=
  Integrable (fun x => |u x|) (vol D) ∧
    FinitePhase.average (vol D) u ∈ interior {r : ℝ | ∃ s, Supports r s}

theorem eligible (r : ℝ) : Eligible D (Const (vol D) r) := by
  refine ⟨((Lp.memLp _).integrable (by norm_num)).abs,?_⟩
  rw [full_domain,interior_univ]
  exact mem_univ _

def squaredV (K : Kernel d) (u : Field D) := ‖u‖^2 + form K u u

theorem squared_constant (K : Kernel d) (r : ℝ) :
    squaredV D K (Const (vol D) r) = (vol D).real univ * r^2 := by
  rw [squaredV,form,integral_congr_ae (increments_zero K r _),FinitePhase.norm_sq]
  simp

structure Data (ρ : ℝ → ℝ → ℝ) : Prop where
  load : ZeroLoad D
  zero : Eligible D (Const (vol D) 0) ∧ (grad D).test (Const (vol D) 0) 0
  member : ∀ ε, 0 < ε → Eligible D (start D ε) ∧ Energy (kernel d ρ ε) (start D ε)
  bound : ∀ ε ∈ Ioo (0 : ℝ) 1, squaredV D (kernel d ρ ε) (start D ε) +
    (∫ x, |start D ε x| ∂vol D) ≤ 2 * (vol D).real univ
  interior : Icc (-1) 1 ⊆ interior {r : ℝ | ∃ s, Supports r s}
  mean : ∀ ε ∈ Ioo (0 : ℝ) 1, FinitePhase.average (vol D) (start D ε) ∈ Icc (-1) 1
  strong : Tendsto (start D) (𝓝[>] 0) (𝓝 (Const (vol D) 0))
  initial : ∀ L : Field D →L[ℝ] ℝ,
    Tendsto (fun ε => L (start D ε)) (𝓝[>] 0) (𝓝 (L (Const (vol D) 0)))

theorem data (ρ : ℝ → ℝ → ℝ) : Data D ρ := by
  have hl : Tendsto (start D) (𝓝[>] 0) (𝓝 (Const (vol D) 0)) :=
    ((FinitePhase.embed (vol D)).tendsto 0).comp state_limit
  refine ⟨zero_load D,⟨eligible D 0,grad_const D 0⟩,
    fun ε _ => ⟨eligible D _,(flat_law (kernel d ρ ε) _).energy⟩,?_,
    by rw [full_domain,interior_univ]; exact subset_univ _,?_,hl,fun L =>
      L.continuous.continuousAt.tendsto.comp hl⟩
  · intro ε h
    rw [start,squared_constant,FinitePhase.potential,← mul_add,mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (FinitePhase.mass_pos _).le
    rw [← sq_abs,state_norm h.1]
    nlinarith [h.1,h.2]
  intro ε h
  rw [start,FinitePhase.on_const]
  exact abs_le.mp ((state_norm h.1).le.trans h.2.le)

end NonLocalLib.Application.M11.Limit
