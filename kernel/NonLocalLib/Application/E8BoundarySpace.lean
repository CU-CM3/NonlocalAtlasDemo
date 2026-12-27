module

public import NonLocalLib.Application.C10Average
public import NonLocalLib.Application.E12Energy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · The restriction norm and compact interior tests

Whole-space Gagliardo energy (81)–(87) in increment coordinates (x,h),
y = x+h. On the domain use restrictions (103)–(104) and the closure in (105).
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

abbrev pairs (n : ℕ) := (volume : Measure (Space n)).prod (volume : Measure (Space n))

def weight (s : ℝ) (h : X) : ℝ := ‖h‖ ^ (-((n:ℝ)/2+s))

def jump (s : ℝ) (u : X → ℝ) (z : X × X) :=
  (u (z.1 + z.2) - u z.1) * weight s z.2

theorem jump_sq (s : ℝ) (u : X → ℝ) (x h : X) :
    jump s u (x,h)^2 = (u (x+h)-u x)^2 * ‖h‖^(-((n:ℝ)+2*s)) := by
  simp only [jump,weight,mul_pow,← Real.rpow_mul_natCast (norm_nonneg h)]
  rw [show -((n:ℝ)/2+s) * ((2:ℕ):ℝ) = -((n:ℝ)+2*s) by push_cast;ring]

theorem jump_meas (hu : Measurable u) (s : ℝ) : Measurable (jump s u) := by
  unfold jump weight
  fun_prop

def sq {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (f : Y → ℝ) := ∫ y, f y^2 ∂μ

structure Whole (s : ℝ) (u : X → ℝ) : Prop where
  meas : Measurable u
  field : MemLp u 2 volume
  diff : MemLp (jump s u) 2 (pairs n)

def energy (s : ℝ) (u : X → ℝ) := sq volume u + sq (pairs n) (jump s u)

def H (s : ℝ) (Ω : Set X) : Set (X → ℝ) :=
  {u | ∃ f, Whole s f ∧ f =ᵐ[volume.restrict Ω] u}

structure Test (Ω : Set X) (φ : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  interior : tsupport φ ⊆ Ω

/-- Approximation in the quotient norm. For each tolerance a new
whole-space extension of the error may be chosen, as in (104). -/
def Approximable (s : ℝ) (Ω : Set X) (u : X → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ φ e : X → ℝ, Test Ω φ ∧ Whole s e ∧
    e =ᵐ[volume.restrict Ω] (fun x => u x - φ x) ∧ energy s e < ε

def Hzero (s : ℝ) (Ω : Set X) := {u ∈ H s Ω | Approximable s Ω u}

def DenseTests (s : ℝ) (Ω : Set X) := ∀ u ∈ H s Ω, Approximable s Ω u

theorem dense_iff : DenseTests s Ω ↔ Hzero s Ω = H s Ω := by
  constructor
  · intro hd
    exact Subset.antisymm (fun _ h => h.1) (fun u hu => ⟨hu,hd u hu⟩)
  · intro he u hu
    exact (show u ∈ Hzero s Ω by rw [he];exact hu).2

end NonLocalLib.Application.E8.Boundary
