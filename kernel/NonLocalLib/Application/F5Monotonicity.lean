module

public import NonLocalLib.Application.F5SignedExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, the normalized energy is nondecreasing

Caffarelli, Roquejoffre and Savin, arXiv:0905.1183v1 (2009), pp. 3, 21 and
25. The proof varies the radial exponent and passes to the sharp limit
under the integral. The physical integrand uses the derivatives of the
mass-normalized convolution with the signed indicator.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

theorem finite_half_energy [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    (hm : Minimal s (ball 0 R) E) (hb : r ≤ R) :
    Integrable (halfEnergy s E r) πx := by
  have hi := plate_integrable hs he hm.1
  have h : Integrable (fun p : Z => if 0 < p.2 ∧ shell p < r then
      weightDensity s E p.1 p.2 else 0) πx := by
    have heq : (fun p : Z => if 0 < p.2 ∧ shell p < r then
        weightDensity s E p.1 p.2 else 0) =
        {p : Z | shell p < r}.indicator (plate s E R) := by
      ext p
      by_cases h : shell p < r
      · simp [indicator,plate,h,h.le.trans hb]
      simp [indicator,h]
    rw [heq]
    exact hi.indicator (measurableSet_lt (shell_cont n).measurable measurable_const)
  simp_rw [funext (half_energy_formula hs he r)]
  exact h.const_mul _

-- claim: F5-t8-1@1
/-- Theorem 8.1, p. 25. The signed Poisson extension (Section 7)
has finite weighted Dirichlet integral on smaller half-balls.
Its normalized energy is nondecreasing on the entire open
interval of radii. Exterior data need no perimeter bound. -/
theorem theorem81 [NeZero n] (hs : 0 < s) (hs' : s < 1) (hR : 0 < R)
    (he : NullMeasurableSet E vol) (hm : minimizesIn s (ball 0 R) E) :
    (∀ p : Z, 0 < p.2 → DifferentiableAt ℝ (signedLift s E) p) ∧
    (∀ r ∈ Ioo 0 R, Integrable (halfEnergy s E r) πx) ∧
    MonotoneOn (phi s E) (Ioo 0 R) := by
  let D := toMeasurable vol E
  have hd : MeasurableSet D := measurableSet_toMeasurable _ _
  have ha : E =ᵐ[vol] D := he.toMeasurable_ae_eq.symm
  have hu := ball_minimum hs hs' hR hd (hm.borel he measurableSet_ball ha)
  have h₀ := signedLift_ae s ha
  have h₁ : halfEnergy s E = halfEnergy s D := by unfold halfEnergy; rw [h₀]
  have h₂ : phi s E = phi s D := by unfold phi; rw [h₁]
  rw [h₀,h₁,h₂]
  refine ⟨fun _ hp => (signedLift_jet hs hd hp).differentiableAt,
    fun _ hr => finite_half_energy hs hd hu hr.2.le,?_⟩
  intro a ha b hb hab
  rw [phi_formula hs hd ha.1,phi_formula hs hd hb.1]
  exact mul_le_mul_of_nonneg_left (sharp_mono hs hs' hd hu ha hb hab) (sq_nonneg _)

#print axioms finite_half_energy
#print axioms theorem81

end NonLocalLib.Application.F5.Reduction
