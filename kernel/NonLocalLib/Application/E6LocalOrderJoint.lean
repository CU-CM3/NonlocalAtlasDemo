module

public import NonLocalLib.Application.E6LocalOrderTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint continuity at both interior and boundary points by diagonal approximation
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

variable {Z : ℕ → domain E} {z : domain E} {p : ℝ × ℝ}

theorem joint (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    Continuous (fun x : (extended E × State E) × ℝ≥0 => evaluate x.1.1 x.1.2 x.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro xs x hx
  let e := fun n : ℕ => (1:ℝ)/((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Z hz hv using fun n => approximate (xs n).1.1 (xs n).1.2 (xs n).2
    (by unfold e; positivity : 0 < e n)
  have hp : Tendsto (fun n => (xs n).1.1.val) atTop (𝓝 x.1.1.val) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hx.fst_nhds.fst_nhds
  have hZ : Tendsto (fun n => (Z n).val) atTop (𝓝 x.1.1.val) := by
    rw [tendsto_iff_dist_tendsto_zero] at hp ⊢
    apply squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_triangle _ (xs n).1.1.val _).trans (add_le_add (hz n).le le_rfl))
    simpa only [zero_add] using he.add hp
  exact E6EulerContinuity.near (along (p:=x.1.1) hZ hx.fst_nhds.snd_nhds hx.snd_nhds)
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hv n).le) he)

def extendedMap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (x : extended E × State E) : C(ℝ≥0,State E) :=
  ⟨fun t => evaluate x.1 x.2 t,(joint E).comp (continuous_const.prodMk continuous_id)⟩

theorem extended_continuous (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    Continuous (extendedMap E) :=
  ContinuousMap.continuous_of_continuous_uncurry (extendedMap E) (joint E)

theorem boundary_mild (hm : 0 < m) (hd : (finrank ℝ E:ℝ) * (1-m) ≤ 2) (f : State E) :
    Mild (localJ m) f (extendedMap E (face hm hd,f)) := by
  have h₀ : ⇑(extendedMap E (face hm hd,f)) = trajectory m f := funext (face_value hm hd f)
  have hc := (extendedMap E (face hm hd,f)).continuous
  rw [h₀] at hc ⊢
  exact (approach_two hm (interior_limit hm hd)).mild (fun n => solved (interior hm hd n)) hc

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
