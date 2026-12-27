module

public import NonLocalLib.Application.P10StateVolume
public import NonLocalLib.Application.P10StateVanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The state-based force as a matrix of consistent entries
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ} {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {Ω : Set (V d)}

variable (D : Medium d Y) (S : Scales Ω Y)
local notation "μ" => Measure.restrict volume Ω

variable (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (hq : q ≠ ∞) [IsFiniteMeasure (Measure.restrict volume Ω)]

local notation "𝔼" => Entry (S.pairing volume ν hp hq)


namespace Medium

def material (g : C(Y,ℝ)) : 𝔼 :=
  (Multiplier.periodic volume S g).entry ν hp hq

def gain (i j : Fin d) : 𝔼 :=
  (longEntry S ν ((D.long.tensor i j).long Ω) hp hq).plus
    (shortEntry (D.localBond.tensor i j) D.β S ν hp hq)

/-- Diagonal of the tensor integral with either unit weight or the remote
shear modulus. -/
def loss (i j : Fin d) (g : C(Y,ℝ)) : 𝔼 :=
  ((longLoss S ν ((D.long.tensor i j).long Ω) g).entry ν hp hq).plus
    ((shortLoss (D.localBond.tensor i j) D.β S g).entry ν hp hq)

/-- The two terms in (α(x)+α(x'))(u(x')-u(x)). -/
def shear (i j : Fin d) : 𝔼 :=
  let α := material S ν hp hq D.α
  let K := D.gain S ν hp hq i j
  (α.after (K.minus (D.loss S ν hp hq i j 1))).plus
    ((K.after α).minus (D.loss S ν hp hq i j D.α))

def weighted (i : Fin d) : 𝔼 :=
  (longEntry S ν ((D.long.linear i).long Ω) hp hq).plus
    ((shortEntry (D.localBond.linear i) D.backward S ν hp hq).damped S.vanish)

def diagonal (i : Fin d) : 𝔼 :=
  ((longLoss S ν ((D.long.linear i).long Ω) 1).entry ν hp hq).plus
    (((shortLoss (D.localBond.linear i) D.backward S 1).entry ν hp hq).damped S.vanish)

/-- The inner nonlocal divergence, one summand for each input component. -/
def divergence (j : Fin d) : 𝔼 :=
  (D.weighted S ν hp hq j).minus (D.diagonal S ν hp hq j)

variable [NeZero d]

def tau : 𝔼 :=
  let invM := (D.inverseVolume S).entry ν hp hq
  let K := material S ν hp hq ((d:ℝ)^2 • D.k)
  ((K.after invM).minus (material S ν hp hq D.α)).after invM

/-- The two state terms have opposite choices of evaluation point but
the same sign. The reversed contrast is retained at finite scales. -/
def stateTerm (i j : Fin d) : 𝔼 :=
  ((D.weighted S ν hp hq i).plus (D.diagonal S ν hp hq i)).after
    ((D.tau S ν hp hq).after (D.divergence S ν hp hq j))

def force (i j : Fin d) : 𝔼 :=
  (D.shear S ν hp hq i j).plus (D.stateTerm S ν hp hq i j)

def acceleration (i j : Fin d) : 𝔼 :=
  (material S ν hp hq D.inverseDensity).after (D.force S ν hp hq i j)

end Medium

#print axioms Medium.force

end NonLocalLib.Application.P10.Periodic.State
