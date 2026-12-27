module

public import NonLocalLib.Application.P19HorizonNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Theorem 6.3, weighted increments of the actual displacement

The domain is allowed to be any bounded measurable body in any positive dimension.
The zero extension realizes the prescribed zero data on the exterior layer.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open NonLocalLib.Kernel

variable {n : ℕ} {R δ A B K t : ℝ}
local notation "X" => Space n

variable {D : Set (Space n)} {u : Space n → Space n} {v : Space n → ℝ}
variable {ξ h : Space n} {J f : ℝ → ℝ}


-- claim: P19-t6-3@1
/-- Theorem 6.3 (6.14), PDF p. 22. For each fixed admissible horizon,
choose two positive constants independently of the displacement in
L²₀(D) ∩ L∞(D). The norm is the essential supremum on D. The left
side is the J-weighted integral in the scaled coordinates of (6.14),
and the right side uses (1.2)-(1.5) with centers in D. This proof uses
a fixed-shift estimate for (6.15), without a uniform-in-δ assertion. -/
theorem weighted_increments [NeZero n] (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    {α : ℝ} (hd : 0 < δ) (ha : δ < α/2) (ha' : α/2 < 1)
    (hf : Cohesive f) (hJ : Influence n J) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
    ∀ U : Field D, MemLp (U : X → X) ⊤ (volume.restrict D) →
    (∫ ξ in ball (0:X) 1, J ‖ξ‖ *
      ∫ x in D, ‖extension U (x+δ • ξ) - extension U x‖^2) ≤
        δ * (K₁ + K₂ * (peak U)^2) * PD δ J f U := by
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have := finite_bonds hJ
  obtain ⟨C,hC,hk⟩ := controlled hD hb hd (ha.trans ha').le hf (bonds_size n J)
    (bonds_ac n J) (bonds_even n J)
  have hw := omega_pos n
  have hp := hf.positive 1 one_pos
  let K := C * omega n / f 1
  have hK : 0 < K := by unfold K;positivity
  refine ⟨K,4*K,hK,by positivity,?_⟩
  intro U hU
  have h := hk U hU
  rw [bonds_formula hJ (bodyInt D (fullSq δ (extension U)))] at h
  refine h.trans_eq ?_
  rw [pd_formula hD hd hf hJ U]
  unfold K
  field_simp

#print axioms weighted_increments

end NonLocalLib.Application.P19.Horizon
