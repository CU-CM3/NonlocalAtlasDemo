module

public import NonLocalLib.Application.P18P19Damage
public import NonLocalLib.Application.P19Fracture
public import NonLocalLib.Kernel.ProcessZone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set NonLocalLib.Application.P18P19.BondFlow
open scoped NNReal ENNReal RealInnerProductSpace
open NonLocalLib.Kernel.ProcessZone

/-!
# P19 · Process-zone estimate including the unit-ball volume
-/

namespace NonLocalLib.Application.P19.Cohesive

open NonLocalLib.Kernel.Trajectory

variable {d : ℕ} (dim : 2 ≤ d) {D : Set (Space d)} (hD : MeasurableSet D)
    {u₀ v₀ : Field D} {p : Profile} (w : Envelope p) (s : SegmentBound u₀ direction)
    {ι : Type*} {T ρ U m r c : ℝ}
    {b : ℝ → Field D} {k : ι → Radial} {u v : ι → ℝ → Field D}

def omega (d : ℕ) := volume.real (Metric.ball (0 : Space d) 1)

/-- Formula (4.2). The force measure has a denominator ε |Bε|,
so the normalized influence needs the factor ε ωd / m. -/
def probability (k : Radial) (m : ℝ) : Measure (Space d) :=
  ENNReal.ofReal (k.ε * omega d / m) • (bonds dim k).m

def zone (k : Radial) (x : Field D) (r m θ : ℝ) : Set (Space d) :=
  {y | ENNReal.ofReal θ < active (probability dim k m) ((bonds dim k).failed x r) y}

include w s

-- claim: P19-t4-1@2
/-- Revised Theorem 4.1 with the normalization of (1.2) and the
corrected initial energy comparison. C simultaneously controls the
mechanical energy of all motions. -/
theorem volumeBound (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hu : ∀ n, (k n).upper ≤ U)
    (sol : ∀ n, Classical ρ T b (gradient dim (k n) hD p) u₀ v₀ (u n) (v n))
    (hm : 0 < m) (norm : ∀ i, IsProbabilityMeasure (probability dim (k i) m))
    (hc : 0 < c) (floor : ∀ a : ℝ, r < |a| → c ≤ p.value a) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t ∈ Icc 0 T,
      total ρ (potential dim (k i) p) (u i) (v i) t ≤ C ∧ ∀ θ : ℝ, 0 < θ →
      (volume.restrict D) (zone dim (k i) (u i t) r m θ) ≤
        ENNReal.ofReal ((k i).ε * omega d * C / (θ * m * c)) := by
  obtain ⟨C, pos, bound⟩ := energyBound dim hD w s hρ hb hu sol
  refine ⟨C, pos, fun i t ht => ⟨(bound i t ht).2, ?_⟩⟩
  intro θ hθ
  have he : bodyPotential dim (k i) p (u i t) ≤ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ ρ / 2 * ‖v i t‖ ^ 2)).trans (bound i t ht).1
  have ow : 0 ≤ omega d := measureReal_nonneg
  have ha := div_nonneg (mul_nonneg (k i).radius.le ow) hm.le
  have hd := (bonds dim (k i)).damage (ν := probability dim (k i) m) hD w ha le_rfl hc floor he
  let := norm i
  have hb := area (measurable_active ((bonds dim (k i)).measurableFailed hD)).aemeasurable hd hθ
  rw [show (k i).ε * omega d / m * (C / c) / θ =
    (k i).ε * omega d * C / (θ * m * c) by ring] at hb
  refine le_trans (measure_mono ?_) hb
  intro x hx
  change ENNReal.ofReal θ < active (probability dim (k i) m)
    ((bonds dim (k i)).failed (u i t) r) x at hx
  exact hx.le

#print axioms volumeBound

end NonLocalLib.Application.P19.Cohesive

end
