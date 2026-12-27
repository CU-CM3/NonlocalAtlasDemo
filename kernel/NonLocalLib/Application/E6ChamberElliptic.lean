module

public import NonLocalLib.Application.E6ChamberGraphEstimate
public import NonLocalLib.Application.E6ChamberReference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the elliptic response under pointwise spectral convergence
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open E6Continue E6Continue.Spectral E6Continue.Spectral.Variation
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open E6EulerDefect (loss nn)
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {m B : ℝ} {M : ℕ → ℝ}

variable [IsFiniteMeasure ν] {f : bounded ν} {F : ℕ → bounded ν}

variable {e : HilbertBasis ℕ ℝ (Base ν)} {a : ℕ → ℝ} {a' : ℕ → ℕ → ℝ}

/-- All graphs act on the same Hilbert basis. The nonlinearities
are allowed to vary at the same time as the multipliers. -/
theorem elliptic_limit (hm : 0 < m) (hp : ∀ n, 0 < M n) (hM : Tendsto M atTop (𝓝 m))
    (hB : 0 < B) (hu : ∀ n, Cap ν (F n).val B) (hf : Cap ν f.val B)
    (g : bounded ν)
    (hg : Graph e a (data f - data g) (state hm f))
    (hs : ∀ n, Graph e (a' n) (data (F n) - data g) (state (hp n) (F n)))
    (ha : ∀ n k, 0 ≤ a' n k)
    (hc : ∀ k, Tendsto (fun n => a' n k) atTop (𝓝 (a k))) :
    Tendsto (fun n => (F n).val) atTop (𝓝 f.val) := by
  obtain ⟨C,hC⟩ := uniform_size hm hp hM hB hu f
  have hn (n : ℕ) :
      ‖(data (F n) - data g) - (data f - data g)‖ ≤ size ν B + size ν B := by
    rw [sub_sub_sub_cancel_right]
    exact (norm_sub_le _ _).trans
      (add_le_add (bounded_data hB.le (hu n)) (bounded_data hB.le hf))
  apply defect_strong hm hp hM hu hf
  intro ε hε
  have ht := hg.defect (X := fun n => data (F n) - data g) (Y := fun n => state (hp n) (F n))
    (Eventually.of_forall hs) (Eventually.of_forall ha) hc
    (Eventually.of_forall hn) (Eventually.of_forall hC) (fixed_pressure hm hp hM f) hε
  simpa only [sub_sub_sub_cancel_right] using ht

#print axioms elliptic_limit

end NonLocalLib.Application.E6Cylinder.Trajectories
