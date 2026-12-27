module

public import NonLocalLib.Application.C13CompactSemigroup
public import NonLocalLib.Application.C13CompactWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A moment bound for small parts of the Bessel probability law
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]

open C10.Average
variable {D S : Set (Space n)} {ν : Measure (Space n)} {B : ℝ}
  {w : ℕ → LpR n p}

def part (ν : Measure X) (D : Set X) (f : X → ℝ) (x : X) :=
  ∫ z in D, f (x-z) ∂ν

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem part_mem [IsProbabilityMeasure ν] (hD : MeasurableSet D) (hp : 1 < p)
    (hf : InP p f) : InP p (part ν D f) ∧
    moment p (part ν D f) ≤ ν.real D * moment p f := by
  let S : Set (X × X) := Prod.snd ⁻¹' D
  have hS : MeasurableSet S := measurable_snd hD
  have hu : MemLp (fun a : X × X => f (a.1-a.2)) (ENNReal.ofReal p) (volume.prod ν) :=
    moved (movePoint n) ν hf
  obtain ⟨i,b⟩ := momentBound ν (ep_one hp.le) ENNReal.ofReal_ne_top (hu.indicator hS.nullMeasurableSet)
  have h (x : X) : (fun z => S.indicator (fun a : X × X => f (a.1-a.2)) (x,z)) =
      D.indicator (fun z => f (x-z)) := by
    funext z
    by_cases hz : z ∈ D <;> simp [S,indicator,hz]
  have hi (x : X) : (∫ z, S.indicator (fun a : X × X => f (a.1-a.2)) (x,z) ∂ν) =
      part ν D f x := by rw [h,integral_indicator hD]; rfl
  simp only [hi,ENNReal.toReal_ofReal (one_pos.trans hp).le] at i b
  refine ⟨i,b.trans_eq ?_⟩
  have e (z : X) :
      (∫ x, ‖S.indicator (fun a : X × X => f (a.1-a.2)) (x,z)‖^p) =
      D.indicator (fun _ => moment p f) z := by
    by_cases hz : z ∈ D
    · simp only [S,indicator,mem_preimage,hz,ite_true]
      exact integral_sub_right_eq_self (μ:=volume) (fun x => ‖f x‖ ^ p) z
    · simp [S,indicator,hz,Real.zero_rpow (one_pos.trans hp).ne']
  simp only [e,integral_indicator hD,setIntegral_const,smul_eq_mul]

end NonLocalLib.Application.C13.Compact
