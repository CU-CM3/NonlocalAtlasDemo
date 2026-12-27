module

public import NonLocalLib.Application.E6LocalOrderStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The data control the spatial modulus independently of the order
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
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

omit [Nontrivial E] in
theorem move_limit (u : State E) :
    Tendsto (fun z => OrderGap.distance volume (move z u) u) (𝓝 0) (𝓝 0) := by
  let M := fun z => Lp.compMeasurePreserving (fun x => x-z)
    (measurePreserving_sub_right volume z) u
  let T : C(E × E,E) := ⟨fun p => p.2-p.1,continuous_snd.sub continuous_fst⟩
  have hM : Continuous M :=
    (continuous_const (y:=u)).compMeasurePreservingLp T.curry.continuous
      (fun z => measurePreserving_sub_right volume z) ENNReal.one_ne_top
  have e (z : E) : (M z : E → ℝ) =ᵐ[volume] move z u :=
    Lp.coeFn_compMeasurePreserving u _
  have he : M 0 = u := by
    apply Lp.ext
    filter_upwards [e 0] with x hx
    rwa [move,sub_zero] at hx
  have h := (hM.tendsto 0).dist (tendsto_const_nhds (x:=u))
  rw [he,dist_self] at h
  apply h.congr' (Eventually.of_forall fun z => ?_)
  rw [E6EulerComparison.dist_eq]
  apply integral_congr_ae
  filter_upwards [e z] with x hx
  rw [hx]

def Modulus (V : ℕ → E → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ z : E, ‖z‖ < δ → ∀ i,
    OrderGap.distance volume (move z (V i)) (V i) ≤ ε

theorem from_data (x : bounded (volume : Measure E))
    {M S H : ℕ → ℝ} (h : ∀ n, System (M n) (S n) (H n) (R n)) :
    Modulus (states R H x) := by
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp
    ((move_limit x.val).eventually (gt_mem_nhds hε))
  refine ⟨δ,hδ,fun z hz n => (translation_bound (h n) x z).trans (hb ?_).le⟩
  rwa [dist_zero_right]

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
