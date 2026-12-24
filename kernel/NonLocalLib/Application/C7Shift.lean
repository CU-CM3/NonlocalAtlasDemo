module

public import NonLocalLib.Application.C7Forms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Restoring coercivity by a mass shift
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7Shift
open MeasureTheory Set NonLocalLib.Application.C7Graph NonLocalLib.Application.C7Comparison NonLocalLib.Application.C7Forms
open NonLocalLib.Kernel.Variational
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C D : ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)

def system (Ω : Set E) (k a t : E × E → ℝ) : Data E E := ⟨Ω,k,a,t,axis⟩

def weak (d : Data E E) (u v : d.space) :=
  (1/2:ℝ) * (∫ z, elastic d (d.state u) (d.state v) z ∂ν) +
    ∫ z, skew d (d.state u) (d.state v) z ∂ν

-- claim: C7-result-4@1
/-- Proposition 2.10, p. 15. The comparison bounds on the projected
kernel imply unique solvability with an explicit mass threshold.
Here C² = A₁ and D² = A₂ in (2.1)–(2.2). -/
theorem shifted (Ω : Set E) (k a t : E × E → ℝ)
    (hk : ∀ z, 0 ≤ k z) (h : Comparison (system Ω k a t) C D)
    (β : ℝ) (hβ : (C*D)^2 + 1/2 ≤ β)
    (f : StrongDual ℝ (system Ω k a t).space) :
    ∃! u, ∀ v, weak (system Ω k a t) u v +
      β * ⟪(system Ω k a t).state u,(system Ω k a t).state v⟫ = f v := by
  let d := system Ω k a t
  let B := form h + β • (pivotLoad d.state).comp d.state
  have hc : IsCoercive B := by
    refine ⟨1/4,by norm_num,fun u => ?_⟩
    change 1/4 * ‖u‖ * ‖u‖ ≤ form h u u + β * ⟪d.state u,d.state u⟫
    rw [real_inner_self_eq_norm_sq]
    have hl : 1/4 * ‖u‖^2 - ((C*D)^2 + 1/2) * ‖d.state u‖^2 ≤ form h u u := lower h u
    linarith only [hl,mul_le_mul_of_nonneg_right hβ (sq_nonneg ‖d.state u‖)]
  have he (u v : d.space) : weak d u v = form h u v := (variational h hk u v).symm
  change ∃! u, ∀ v, weak d u v + β * ⟪d.state u,d.state v⟫ = f v
  simp_rw [he]
  exact NonLocalLib.Kernel.Variational.existsUnique B hc f

#print axioms shifted

end NonLocalLib.Application.C7Shift
