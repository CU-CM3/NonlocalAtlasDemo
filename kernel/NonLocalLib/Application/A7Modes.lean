module

public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Application.A7FifthMeanDecay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · The integral eigenspace that selects the asymptotic profile
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
open Real Module

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

open Jump.Square ProfileFlow
variable {U : Set X} {d : X → ℝ} {b : ℝ}

def gain (J : X → ℝ) (U : Set X) (w : SquareData U) (x : X) :=
  ∫ y in U, J (x-y)*w y

def Mode (J : X → ℝ) (U : Set X) (h : X → ℝ) (w : SquareData U) :=
  ∀ᵐ x ∂volume.restrict U, h x*w x = gain J U w x

def Projection (J : X → ℝ) (U : Set X) (h : X → ℝ) (w q : SquareData U) :=
  Mode J U h q ∧ ∀ y, Mode J U h y → ⟪q,y⟫ = ⟪w,y⟫

def degree (J : X → ℝ) (U : Set X) (x : X) := ∫ y in U, J (x-y)

def gap (J : X → ℝ) (U : Set X) := beta (volume.restrict U) (fun x y => J (x-y))

def excess (J : X → ℝ) (U : Set X) (x : X) := degree J U x - gap J U

theorem mode_on (hU : IsOpen U) {k : Jump.Rate X} (hk : ∀ x ∈ U, ∀ y ∈ U, k.k x y = J (x-y))
    {B : SquareData U →L[ℝ] SquareData U} (hB : Acts k d B) (b : ℝ) (w : SquareData U) :
    shift B b w = 0 ↔ Mode J U (fun x => d x-b) w := by
  rw [mode_equiv hB,Mode]
  have hi : ∀ᵐ x ∂volume.restrict U, x ∈ U := ae_restrict_mem hU.measurableSet
  apply eventually_congr
  filter_upwards [hi] with x hx
  have hh : spread k w x = gain J U w x := by
    apply integral_congr_ae
    filter_upwards [hi] with y hy
    rw [hk x hx y hy]
  rw [hh]

theorem projection_on (hU : IsOpen U) {k : Jump.Rate X}
    (hk : ∀ x ∈ U, ∀ y ∈ U, k.k x y = J (x-y))
    {B : SquareData U →L[ℝ] SquareData U} (hB : Acts k d B)
    {w q : SquareData U} (h : Projects (shift B b) w q) :
    Projection J U (fun x => d x-b) w q :=
  ⟨(mode_on hU hk hB b _).mp h.1,fun y hy => h.2 y ((mode_on hU hk hB b _).mpr hy)⟩

theorem degree_ae (hU : IsOpen U) {k : Jump.Rate X}
    (hk : ∀ x ∈ U, ∀ y ∈ U, k.k x y = J (x-y)) :
    ∀ᵐ x ∂volume.restrict U, degree J U x = ∫ y in U, k.k x y := by
  have hi := ae_restrict_mem (μ:=volume) hU.measurableSet
  filter_upwards [hi] with x hx
  exact integral_congr_ae (hi.mono fun y hy => (hk x hx y hy).symm)

end NonLocalLib.Application.A7.Fifth
