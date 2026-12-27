module

public import NonLocalLib.Application.E6ChamberCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The positive difference is an admissible cylinder test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
variable {b : ℝ} {a : tests Ω} {p : tests (univ : Set E)}
def wallTest (a : tests Ω) {p : tests everywhere} (hp : ∀ z, 0 ≤ p.val z + b)
    (n : ℕ) : tests Ω := by
  let F := cutoff b n ∘ (a.val - p.val)
  have ha : Core Ω a.val := a.property
  have hc : Core univ p.val := p.property
  have hs : tsupport F ⊆ tsupport a.val := by
    apply closure_mono
    intro z hz he
    apply hz
    change SignTest.smooth n (a.val z - p.val z - b) = 0
    rw [he]
    apply Real.smoothTransition.zero_of_nonpos
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith only [hp z])
  exact ⟨F,(cutoff_smooth b n).comp (ha.smooth.sub hc.smooth),
    ha.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) hs,
    fun z h => ha.lateral z (hs h)⟩

omit [Nontrivial E] in
theorem wall_gradient (a : tests Ω) (hp : ∀ z, 0 ≤ p.val z + b) (n : ℕ) :
    ∀ᵐ z ∂cylinder E, interior volume Ω hσ (wallTest a hp n) z =
      deriv (cutoff b n) ((a.val - p.val) (WithLp.toLp 2 z)) •
        ((interior volume Ω hσ a - interior volume everywhere hσ p) z) := by
  have ha : Core Ω a.val := a.property
  have hc : Core univ p.val := p.property
  have ht : Core Ω (cutoff b n ∘ (a.val - p.val)) := (wallTest a hp n).property
  have hd : Core univ (a.val - p.val) :=
    ⟨ha.smooth.sub hc.smooth,ha.compact.sub hc.compact,fun _ _ => mem_univ _⟩
  filter_upwards [lift_ae (μ := volume) hσ ha,lift_ae (μ := volume) hσ hc,
    lift_ae (μ := volume) hσ ht,Lp.coeFn_sub (lift volume hσ ha) (lift volume hσ hc)]
    with z h₁ h₂ h₃ h₄
  change lift volume hσ ht z = _ • ((lift volume hσ ha - lift volume hσ hc) z)
  rw [Pi.sub_apply] at h₄
  rw [h₃,h₄,h₁,h₂,hd.field_compose (cutoff_smooth b n)]
  unfold field _root_.gradient
  rw [fderiv_sub (ha.diff _) (hc.diff _),map_sub,smul_sub]

end NonLocalLib.Application.E6Cylinder.Trajectories
