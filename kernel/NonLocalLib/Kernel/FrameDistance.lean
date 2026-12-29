module
public import NonLocalLib.Kernel.FramePair
public import NonLocalLib.Kernel.FrameGapLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small directional errors upgrade weak convergence on one body
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Observation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
variable {U : Set E} {u : ℕ → E → F} {w G : E → F} {t : ℕ → ℝ} {r M : ℝ}
variable {μ : Measure E} [IsFiniteMeasure μ] {A : E → F} {x : E}

/-- For each tolerance there is a common positive limiting scale,
with the actual translation length allowed to vary along the sequence. -/
def SmallShifts (μ : Measure E) (U : Set E) (A : E → F) (u : ℕ → E → F) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ r : ℝ, 0 < r ∧ ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧
    Tendsto t atTop (𝓝 r) ∧ ∀ᶠ n in atTop, fieldError μ U A (t n) (u n) ≤ a

theorem Frame.small_distance (h : Frame μ A) [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (hz : ∀ n y, y ∉ U → u n y = 0)
    (hu : ∀ n, Measurable (u n)) (hM : 0 ≤ M) (hb : ∀ n, ∀ᵐ y, ‖u n y‖ ≤ M)
    (hw : Tested U u)
    {c : ℝ} (hc : 0 < c) (hc' : ∀ y, c * ‖y‖^2 ≤ ∫ ξ, ⟪y,A ξ⟫^2 ∂μ)
    (hs : SmallShifts μ U A u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ × ℕ in atTop, (∫ x in U, ‖u p.1 x-u p.2 x‖ ^ 2) < ε := by
  obtain ⟨r,hr,t,ht,hv,he⟩ := hs (c*ε/8) (by positivity)
  have hi := (h.avg_limit hU hz hu hM hb hw ht hr hv).const_mul (4*M)
  rw [mul_zero] at hi
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [hi.eventually (gt_mem_nhds (show 0 < c*ε/2 by positivity)),
    eventually_ge_atTop (N,N)] with p hp hn
  have h₁ := hN p.1 hn.1
  have h₂ := hN p.2 hn.2
  have h₃ := h.compare_on (U := U) (hu p.1) (hu p.2) hM (hb p.1) (hb p.2)
    (ht p.1) (ht p.2) hc hc'
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [h₁,h₂,h₃,hp]

#print axioms Frame.small_distance

end NonLocalLib.Kernel.Observation
