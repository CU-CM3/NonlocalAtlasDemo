module

public import NonLocalLib.Application.E6LocalOrderNear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation by a fixed local time grid for signed L¹ data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

variable {u : bounded (volume : Measure E)}

variable {F : ℕ → Flow (bounded (volume : Measure E))} {t τ : ℝ≥0} {τs : ℕ → ℝ≥0}
    {f g : State E} {fs : ℕ → State E}

def grid (m : ℝ) (t : ℝ≥0) (i : ℕ) (f : State E) :=
  if t = 0 then f else euler (localJ m) t i f

theorem Approach.grid_lip (a : Approach m h M S H R) (t : ℝ≥0) (i : ℕ) :
    LipschitzWith 1 (grid m t i : State E → State E) := by
  unfold grid
  by_cases ht : t = 0
  · simp only [ht,ite_true]
    exact LipschitzWith.id
  have hp : 0 < width t i := E6EulerGrid.width_pos (pos_of_ne_zero ht) i
  have hl : LipschitzWith 1 (E6Mild.step (localJ m) (width t i) : State E → State E) :=
    (bounded_dense volume).lipschitzWith_extend (a.lip hp)
  simp only [ht,ite_false]
  simpa only [one_pow,euler] using hl.iterate (i+1)

theorem Approach.grid_bounded (a : Approach m h M S H R)
    (hF : ∀ n, BoundedFlow (bond E (S n)) (M n) (R n) (F n))
    (ht : Tendsto τs atTop (𝓝 t)) (u : bounded (volume : Measure E)) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      dist ((F n).evolve (τs n) u.val) (grid m t i u.val) < ε := by
  obtain ⟨δ,hδ,hk⟩ := a.fine hF ht u he
  simp only [Flow.agree]
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht'|ht'
  · subst t
    simp only [grid,ite_true]
    exact Eventually.of_forall fun _ => hk _ (half_pos hδ) (half_lt_self hδ) 0 (by simp)
  filter_upwards [(E6EulerGrid.width_zero t).eventually (gt_mem_nhds hδ)] with i hi
  have hp := E6EulerGrid.width_pos ht' i
  simp only [grid,ht'.ne',ite_false,euler,a.agree hp]
  exact hk _ hp hi _ (E6EulerGrid.exact_time t i)

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
