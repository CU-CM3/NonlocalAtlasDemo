module

public import NonLocalLib.Application.P10StateLoaded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P10, Theorem 4.10. Strong reconstruction of displacement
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

variable [NeZero d]
local notation "𝒟" => Pairing.vector (S.pairing volume ν hp hq) (Fin d)
local notation "Eₚ" => Fin d → Lp ℝ p (Measure.restrict volume Ω)
local notation "Zₚ" => Fin d → Lp ℝ p (Measure.prod (Measure.restrict volume Ω) ν)
local notation "Uₚ" => Fin d → Lp C(Y,ℝ) p (Measure.restrict volume Ω)

open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
local notation "ℛ" => Bridge.vector (S.bridge volume ν hp) (Fin d)


namespace Medium

def inertia : Entry 𝒟 := coeff S ν hp hq D.massDensity
def reciprocal : Entry 𝒟 := coeff S ν hp hq D.inverseDensity

omit [NeZero d] in
theorem undo_density (z : Zₚ) :
    (D.inertia S ν hp hq).direct.effective ((D.reciprocal S ν hp hq).direct.effective z) = z :=
  Consistent.effective_inverse _ _
    (regular_inverse S ν hp hq D.massDensity D.inverseDensity
      (fun y => mul_inv_cancel₀ (D.density_pos y).ne')) z

omit [NeZero d] in
theorem undo_physical (n : ℕ) (v : Eₚ) :
    (D.inertia S ν hp hq).direct.micro n ((D.reciprocal S ν hp hq).direct.micro n v) = v :=
  physical_inverse S ν hp hq D.massDensity D.inverseDensity
    (fun y => mul_inv_cancel₀ (D.density_pos y).ne') n v

/-- Equation (4.1), with acceleration divided through by the actual density. -/
def microscopic (n : ℕ) (b : ℝ → Eₚ) (x y : Eₚ) (t : ℝ) (w z : ℝ → Eₚ) :=
  let Q := (D.reciprocal S ν hp hq).direct.micro n
  System (Q.comp (D.physicalForce S ν hp hq n)) 0 (Q ∘ b) x y t w z

/-- Equation (4.3) on the full product space. -/
def effectiveMotion (b : ℝ → Zₚ) (x y : Zₚ) (t : ℝ) (u v : ℝ → Zₚ) :=
  let Q := (D.reciprocal S ν hp hq).direct.effective
  System (Q.comp (D.limitForce S ν hp hq)) 0 (Q ∘ b) x y t u v

theorem effectiveMotion.weighted {b : ℝ → Zₚ} {x y : Zₚ} {t : ℝ} {u v : ℝ → Zₚ}
    (h : D.effectiveMotion S ν hp hq b x y t u v) :
    ∀ s ∈ Icc 0 t, ∃ a, HasDerivWithinAt v a (Icc 0 t) s ∧
      (D.inertia S ν hp hq).direct.effective a = D.limitForce S ν hp hq (u s) + b s :=
  density_equation _ _ _ (D.undo_density S ν hp hq) h

theorem microscopic.weighted (n : ℕ) {b : ℝ → Eₚ} {x y : Eₚ} {t : ℝ} {u v : ℝ → Eₚ}
    (h : D.microscopic S ν hp hq n b x y t u v) :
    ∀ s ∈ Icc 0 t, ∃ a, HasDerivWithinAt v a (Icc 0 t) s ∧
      (D.inertia S ν hp hq).direct.micro n a = D.physicalForce S ν hp hq n (u s) + b s :=
  density_equation _ _ _ (D.undo_physical S ν hp hq n) h

-- claim: P10-t4-10@1
/-- Theorem 4.10, p. 1450, including (4.9). For all displacement and
velocity fields with continuous periodic fibers, and every time-continuous
load in that space, construct a twice continuously differentiable solution
whose inclusion is the unique two-scale solution. Every microscopic solution
for the three sampled data has the asserted limit at every fixed time. -/
theorem reconstruction {t : ℝ} (ht : 0 < t) {b : ℝ → Uₚ}
    (hb : ContinuousOn b (Icc 0 t)) (x y : Uₚ) :
    let R := ℛ
    let Q := (D.reciprocal S ν hp hq).direct
    let F := (D.forces S ν hp hq).direct
    ∃ u v, ContDiffOn ℝ 2 u (Icc 0 t) ∧
      System (Q.regular.comp F.regular) 0 (Q.regular ∘ b) x y t u v ∧
      D.effectiveMotion S ν hp hq (R.embed ∘ b) (R.embed x) (R.embed y) t
        (R.embed ∘ u) (R.embed ∘ v) ∧
      (∀ w z, D.effectiveMotion S ν hp hq (R.embed ∘ b) (R.embed x) (R.embed y) t w z →
        EqOn w (R.embed ∘ u) (Icc 0 t) ∧ EqOn z (R.embed ∘ v) (Icc 0 t)) ∧
      ∀ w z : ℕ → ℝ → Eₚ, (∀ n, D.microscopic S ν hp hq n (R.sample n ∘ b)
        (R.sample n x) (R.sample n y) t (w n) (z n)) →
        ∀ s ∈ Icc 0 t, Tendsto (fun n => ‖w n s - R.sample n (u s)‖) atTop (𝓝 0) :=
  loaded_motion (D.reciprocal S ν hp hq).direct (D.forces S ν hp hq).direct
    (exact_sample S ν hp hq D.inverseDensity) ht hb x y

#print axioms reconstruction
#print axioms effectiveMotion.weighted

end Medium

end NonLocalLib.Application.P10.Periodic.State
