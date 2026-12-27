module

public import NonLocalLib.Application.E6CylinderPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Bounded-data evolution in the half-cylinder
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : Space E → ℝ}
local notation "ν₀" => μ.restrict Ω

variable {hσ : σ ∈ Ioo (0:ℝ) 2} {K : Set (Space E)}

open NonLocalLib.Kernel ContractiveExtension ImplicitFlow E6StepMoment
open E6Continue.Clock (mu mu_pos)
open E6Mild (Resolver)
open E6EulerContinuity (Limit)

/-- A solution in the sense of Definition 4.2. Data and states are bounded
members of L¹ on a finite-measure set. The extension is a Bochner L²
class on the whole time axis, examined at positive times. -/
structure Solution (hb : Bornology.IsBounded Ω) (m : ℝ)
    (f : bounded (μ.restrict Ω)) (u : ℝ≥0 → bounded (μ.restrict Ω))
    (W : Curve (chamber μ Ω hσ)) : Prop where
  start : u 0 = f
  continuous : Continuous fun t => (u t).val
  bounded_at : ∀ t > 0, MemLp (⇑(u t).val) ⊤ (μ.restrict Ω)
  bound : ∀ B ≥ 0, Cap (μ.restrict Ω) f.val B → ∀ t, Cap (μ.restrict Ω) (u t).val B
  energy : mu σ * (∫ t, ‖W t‖^2) ≤ storage (μ.restrict Ω) m f.val
  on_interval : ∀ R > (0:ℝ), MemLp (⇑W) 2 (volume.restrict (Icc 0 R))
  trace : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ⇑(tr μ hb hσ (W t)) =ᵐ[μ.restrict Ω]
    fun x => pressure m ((u t.toNNReal).val x)
  weak : Physical u W

omit [BorelSpace E] in
theorem all_data (hb : Bornology.IsBounded Ω) {g : E → ℝ} (hg : MemLp g ⊤ ν₀) :
    ∃ f : bounded ν₀, ⇑f.val =ᵐ[ν₀] g := by
  let _ : IsFiniteMeasure ν₀ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hf := hg.integrable (show 1 ≤ (⊤ : ℝ≥0∞) from le_top)
  exact ⟨⟨hf.toL1 _,hg.ae_eq hf.coeFn_toL1.symm⟩,hf.coeFn_toL1⟩

variable [Nontrivial E] {m : ℝ}

-- claim: E6-t7-2@1
/-- Theorem 7.2, p. 20 of arXiv:1104.0306v1. On every bounded open
domain the same implicit scheme produces a continuous L¹ trajectory and a
finite-energy extension for each bounded datum. The order estimate (7.6)
is stated for these constructed solutions. -/
theorem evolution (μ : Measure E) [μ.IsAddHaarMeasure]
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) :
    (∀ g : E → ℝ, MemLp g ⊤ (μ.restrict Ω) →
      ∃ f : bounded (μ.restrict Ω), ⇑f.val =ᵐ[μ.restrict Ω] g) ∧
    ∃ (J : Resolver (μ.restrict Ω)) (Z : ℝ → bounded (μ.restrict Ω) → chamber μ Ω hσ)
      (U : ℝ≥0 → bounded (μ.restrict Ω) → bounded (μ.restrict Ω))
      (W : bounded (μ.restrict Ω) → Curve (chamber μ Ω hσ)),
      Resolves μ hb hσ m J Z ∧ Limit J U ∧
      (∀ f, Solution hb m f (fun t => U t f) (W f)) ∧
      ∀ t f g, OrderGap.gap (μ.restrict Ω) (U t f).val (U t g).val ≤
        OrderGap.gap (μ.restrict Ω) f.val g.val := by
  let _ : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let _ : TopologicalSpace.SeparableSpace (chamber μ Ω hσ) := separable μ Ω hσ
  obtain ⟨J,Z,hJ⟩ := resolve μ ho hb hσ hm
  have hS := hJ.scheme ho hm
  obtain ⟨U,W,hU,hW,hc⟩ := hS.solve
  refine ⟨fun _ hg => all_data hb hg,J,Z,U,W,hJ,hU,fun f => ?_,?_⟩
  · have he := hW f
    refine ⟨he.start,he.continuous,fun t _ => (U t f).property,he.bound,
      by rw [← curve_norm]; exact he.energy,
      fun _ _ => (Lp.memLp (W f)).restrict _,?_,
      physical ho hb _ _ (hS.continuous_state hU f one_pos) he.equation⟩
    filter_upwards [he.trace] with t ht
    rw [ht]
    exact state_ae hm _
  intro t f g
  simpa only [ContractiveExtension.integral] using hc t f g

#print axioms physical
#print axioms evolution

end NonLocalLib.Application.E6Cylinder
