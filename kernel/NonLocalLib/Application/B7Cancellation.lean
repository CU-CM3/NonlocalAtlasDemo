module

public import NonLocalLib.Application.C7Lifting
import Mathlib.Tactic.Positivity

/-!
# B7 · Scalar nonsymmetric Dirichlet problem

The scalar increment has projection 1. Use the repaired cancellation
hypothesis with a common lower bound on truncated rows.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7Cancellation
open MeasureTheory Set Filter NonLocalLib.Application.C7Graph NonLocalLib.Application.C7Comparison
open NonLocalLib.Application.C7Truncation NonLocalLib.Application.C7Lifting
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C D P : ℝ}

local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

def scalar (Ω : Set E) (k a t : E × E → ℝ) : Data E ℝ := ⟨Ω,k,a,t,fun _ => 1⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem increment (Ω : Set E) (k a t : E × E → ℝ) (u : E → ℝ) (z : E × E) :
    (scalar Ω k a t).inc u z = u z.1-u z.2 := by
  simp [Data.inc,scalar]

-- claim: B7-t3-5@2
/-- Theorem 3.5 in the version with controlled cancellation. The
nonzero exterior data are encoded by both weighted scalar differences
on incident pairs. The unknown v is the unique zero-exterior correction. -/
theorem exterior (Ω : Set E) (k a t : E × E → ℝ)
    (h : Comparison (scalar Ω k a t) C D)
    (hc : Cancellation (scalar Ω k a t)) (hP : 0 ≤ P)
    (pk : ∀ u : (scalar Ω k a t).space,
      ‖(scalar Ω k a t).state u‖^2 ≤ P * ‖(scalar Ω k a t).field u‖^2)
    (f : StrongDual ℝ (scalar Ω k a t).space)
    (g : E → ℝ) (p : Y × Y) (hg : encoded (scalar Ω k a t) g p)
    (hb : ‖p.2‖ ≤ C * ‖p.1‖) :
    (∃! v : (scalar Ω k a t).space, evaluate h (p+pair h v) = f) ∧
    let c := 1 / (2*(P+1))
    ∀ v : (scalar Ω k a t).space, evaluate h (p+pair h v) = f →
      encoded (scalar Ω k a t) (fun x => g x + (scalar Ω k a t).state v x) (p+pair h v) ∧
      (∀ᵐ x ∂volume, x ∉ Ω → g x + (scalar Ω k a t).state v x = g x) ∧
      ‖(p+pair h v).1‖^2 ≤ ((1/c)^2 + ((1+C*D)/c+1)^2) * (‖f‖^2+‖p.1‖^2) := by
  obtain ⟨H,H'⟩ := solve_exterior h hc hP pk f p hb
  refine ⟨H,fun v hv => ⟨encoded_add hg (pair_encoded h v),?_,H' v hv⟩⟩
  filter_upwards [(scalar Ω k a t).outside v] with x hx
  intro he
  rw [hx he,add_zero]

#print axioms exterior

end NonLocalLib.Application.B7Cancellation
