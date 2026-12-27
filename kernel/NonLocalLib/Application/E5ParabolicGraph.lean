module

public import NonLocalLib.Application.E5ParabolicOscillation
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing representatives from the essential graph of bounded data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1
local notation "bond" => jumps μ 1 c
variable {G P T : Energy (jumps μ 1 c)} {D₁ W₀ W₁ : E → ℝ}

variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable {b' t₀ t₁ α₀ ξ : ℝ}

variable {F G₀ : E → ℝ}

def traceGraph (μ : Measure E) (u : E → ℝ) :=
  (μ.map (fun x => (x,u x))).support

structure Realized (μ : Measure E) (u F : E → ℝ) : Prop where
  meas : Measurable u
  agree : F =ᵐ[μ] u
  point : ∀ x, (x,F x) ∈ traceGraph μ u

omit [BorelSpace E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem graph_ae (μ : Measure E) (hu : Measurable u) :
    ∀ᵐ x ∂μ, (x,u x) ∈ traceGraph μ u := by
  exact ae_of_ae_map (p:=fun y => y ∈ traceGraph μ u)
    (measurable_id.prodMk hu).aemeasurable Measure.support_mem_ae

omit [BorelSpace E] [Nontrivial E] in
theorem realize (hu : Measurable u) (hb : ∀ᵐ x ∂μ, u x ∈ Icc (0:ℝ) A) :
    ∃ F, Realized μ u F := by
  let T := Icc (0:ℝ) A
  let S := {p : E × T | (p.1,(p.2:ℝ)) ∈ traceGraph μ u}
  have hc : IsClosed S := Measure.isClosed_support.preimage
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hi := isClosedMap_fst_of_compactSpace S hc
  have he : Prod.fst '' S ∈ ae μ := by
    filter_upwards [graph_ae μ hu,hb] with x hx hy
    exact ⟨(x,⟨u x,hy⟩),hx,rfl⟩
  have hall := Measure.support_subset_of_isClosed hi he
  rw [Measure.support_eq_univ] at hall
  have hv (x : E) : ∃ a : ℝ, (x,a) ∈ traceGraph μ u ∧
      ((x,u x) ∈ traceGraph μ u → a = u x) := by
    by_cases hx : (x,u x) ∈ traceGraph μ u
    · exact ⟨u x,hx,fun _ => rfl⟩
    obtain ⟨⟨y,b⟩,hy,he⟩ := hall (mem_univ x)
    change y = x at he
    subst y
    exact ⟨b,hy,fun hz => (hx hz).elim⟩
  choose F hF h₁ using hv
  exact ⟨F,hu,(graph_ae μ hu).mono h₁,hF⟩

end NonLocalLib.Application.E5Parabolic
