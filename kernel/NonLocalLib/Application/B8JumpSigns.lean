module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8JumpGreen
public import NonLocalLib.Application.B8JumpConcentrate
public import NonLocalLib.Application.B8JumpCompetitor
public import NonLocalLib.Kernel.JumpFormFailure
public import NonLocalLib.Application.B8AdjointEvery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · The two signs of the fractional initial value problem
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Jump

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm

variable {l r x y α c T : ℝ}

open NonLocalLib.Application.B8.Adjoint

def WellPosed (α : ℝ) (Ω : Set ℝ) (T : ℝ) (x : H) :=
  let k := kernel α (coeff α)
  ∃ u, Strong Ω k T x u ∧ Dissipative Ω k T x u ∧
    (∃ B, ∀ t ∈ Icc 0 T, u t ∈ domain volume Ω k ∧ energy k (u t) ≤ B) ∧
    ∀ w, Dissipative Ω k T x w → EqOn u w (Icc 0 T)

-- claim: B8-t4-1@2
/-- Theorem 4.1 with explicit sign conventions. The dissipative sign gives
existence and uniqueness. The positive weak sign admits finite-energy data
that cannot start any absolutely continuous trajectory. -/
theorem sign_alternative (ha : 0 < α) (ha' : α < 1) :
    (∀ u v : ℝ → ℝ, Integrable (tested α u v) (volume.prod volume) →
      (∫ x, v x * marchaud α u x) =
        ∫ z, product (kernel α (coeff α)) u v z ∂volume.prod volume) ∧
    (∀ L R T : ℝ, 0 < T → ∀ x : H,
      x ∈ domain volume (Ioo L R) (kernel α (coeff α)) → WellPosed α (Ioo L R) T x) ∧
    (∃ x ∈ disk (volume : Measure ℝ) (Ioo 0 1) (kernel α (coeff α)),
      ∀ T : ℝ, 0 < T → ¬ ∃ u v, PositivePath α T x u v) ∧
    (1/2 < α → pulse 0 1 ∈ V α (coeff α) ∧
      ∀ T : ℝ, 0 < T → ¬ ∃ u v, PositivePath α T (pulse 0 1) u v) := by
  have hc := positive ha ha'
  have hm := measurable α (coeff α)
  have hk := nonneg α hc
  refine ⟨fun _ _ h => green h,?_,JumpForm.obstruction hm hk (unbounded ha ha' hc),
    fun h => pulse_failure h ha'⟩
  intro L R T ht x hx
  obtain ⟨u,hs,hw,hu⟩ := descent hm hk ht hx
  exact ⟨u,hs,hw,hs.every hm hk ht hx,hu⟩

#print axioms sign_alternative

end NonLocalLib.Application.B8.Jump
