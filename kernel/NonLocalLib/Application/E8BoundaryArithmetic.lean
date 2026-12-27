module

public import NonLocalLib.Application.E8BoundarySpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary estimates for both components of the Sobolev norm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {F G : Y → ℝ}

theorem sq_nn (μ : Measure Y) (F : Y → ℝ) : 0 ≤ sq μ F :=
  integral_nonneg fun _ => sq_nonneg _

theorem sq_int (h : MemLp F 2 μ) : Integrable (fun y => F y ^ 2) μ :=
  (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h

theorem sq_add (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    sq μ (F+G) ≤ 2*(sq μ F + sq μ G) := by
  have hi := sq_int hF
  have hj := sq_int hG
  unfold sq
  rw [← integral_add hi hj,← integral_const_mul]
  refine integral_mono (sq_int (hF.add hG)) ((hi.add hj).const_mul 2) ?_
  intro y
  simp only [Pi.add_apply]
  linarith [sq_nonneg (F y-G y)]

theorem sq_scale (a : ℝ) (μ : Measure Y) (F : Y → ℝ) :
    sq μ (fun y => a*F y) = a^2 * sq μ F := by
  simp only [sq,mul_pow,integral_const_mul]

theorem energy_nn (s : ℝ) (u : X → ℝ) : 0 ≤ energy s u :=
  add_nonneg (sq_nn _ _) (sq_nn _ _)

theorem jump_add (s : ℝ) (u f : X → ℝ) :
    jump s (u+f) = jump s u + jump s f := by
  funext z
  simp only [jump,Pi.add_apply]
  ring

theorem Whole.add (hu : Whole s u) (hf : Whole s f) : Whole s (u+f) :=
  ⟨hu.meas.add hf.meas,hu.field.add hf.field,by rw [jump_add];exact hu.diff.add hf.diff⟩

theorem energy_add (hu : Whole s u) (hf : Whole s f) :
    energy s (u+f) ≤ 2*(energy s u + energy s f) := by
  unfold energy
  rw [jump_add]
  linarith only [sq_add hu.field hf.field,sq_add hu.diff hf.diff]

theorem jump_scale (s a : ℝ) (u : X → ℝ) :
    jump s (fun x => a*u x) = fun z => a*jump s u z := by
  funext z
  simp only [jump]
  ring

theorem Whole.scale (hu : Whole s u) (a : ℝ) : Whole s (fun x => a*u x) :=
  ⟨measurable_const.mul hu.meas,hu.field.const_mul a,
    by rw [jump_scale];exact hu.diff.const_mul a⟩

theorem energy_scale (s a : ℝ) (u : X → ℝ) :
    energy s (fun x => a*u x) = a^2 * energy s u := by
  rw [energy,jump_scale,sq_scale,sq_scale,energy,mul_add]

end NonLocalLib.Application.E8.Boundary
