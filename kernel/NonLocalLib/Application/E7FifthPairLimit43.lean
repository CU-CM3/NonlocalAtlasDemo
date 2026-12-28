module

public import NonLocalLib.Application.E7FifthJoint43
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Passing the limit to both ends of a spatial pair

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
Almost everywhere convergence on the original time-space product
implies convergence for both pressure arguments on the triple product.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Entropy
open Dissipation E6Continue.Spectral E7Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {H h g W : ℝ → ℝ} {v A₀ J P : E → ℝ} {G : E → E} {w : Waves E}

variable {m d B₀ : ℕ → ℝ} {Q : ℕ → E → ℝ} {F V₀ : ℕ → ℝ → E → ℝ}
    {G₁ : ℕ → ℝ → E → E} {W₁ : ℕ → ℝ → Waves E}

omit [Nontrivial E] in
theorem simultaneous (h : ∀ᵐ p ∂(clock T).prod (volume : Measure E),
    Tendsto (fun i => F i p.1 p.2) atTop (𝓝 (U p.1 p.2))) :
    ∀ᵐ p ∂(clock T).prod (pairs E),
      Tendsto (fun i => F i p.1 p.2.1) atTop (𝓝 (U p.1 p.2.1)) ∧
      Tendsto (fun i => F i p.1 p.2.2) atTop (𝓝 (U p.1 p.2.2)) := by
  have h₁ := (measurePreserving_prodAssoc (clock T) (volume : Measure E)
    (volume : Measure E)).symm MeasurableEquiv.prodAssoc
  have h₂ : QuasiMeasurePreserving (fun p : ℝ × E × E => (p.1,p.2.1))
      ((clock T).prod (pairs E)) ((clock T).prod volume) :=
    Measure.quasiMeasurePreserving_fst.comp h₁.quasiMeasurePreserving
  have h₃ : MeasurePreserving (Prod.map id Prod.swap) ((clock T).prod (pairs E))
      ((clock T).prod (pairs E)) :=
    (MeasurePreserving.id (clock T)).prod Measure.measurePreserving_swap
  exact (h₂.ae h).and ((h₂.comp h₃.quasiMeasurePreserving).ae h)

theorem density_limit (s : ℝ) (h : ∀ᵐ p ∂(clock T).prod (volume : Measure E),
    Tendsto (fun i => F i p.1 p.2) atTop (𝓝 (U p.1 p.2))) :
    ∀ᵐ p ∂(clock T).prod (pairs E),
      Tendsto (fun i => density s (F i) p) atTop (𝓝 (density s U p)) := by
  filter_upwards [simultaneous h] with p hp
  exact (((hp.1.sub hp.2).pow 2).const_mul
    (radial (Dissipation.order E s+2) (p.2.1-p.2.2))).const_mul (coefficient E (2-2*s))

structure Approximation (s T A a : ℝ) (m d B₀ : ℕ → ℝ) (U : ℝ → E → ℝ)
    (F V₀ : ℕ → ℝ → E → ℝ) (G₁ : ℕ → ℝ → E → E) (W₁ : ℕ → ℝ → Waves E) : Prop where
  pos : ∀ i, 0 < m i
  small : ∀ i, m i ≤ 1
  visc : ∀ i, 0 < d i
  limit : Tendsto m atTop (𝓝 0)
  strips : ∀ i, Strip s (d i) (m i) T (B₀ i) (F i) (V₀ i) (G₁ i) (W₁ i)
  meas : Measurable (Function.uncurry U)
  start : Edge A a (fun i => F i 0) (U 0)
  finish : Edge A a (fun i => F i T) (U T)
  spacetime : ∀ᵐ p ∂(clock T).prod (volume : Measure E),
    Tendsto (fun i => F i p.1 p.2) atTop (𝓝 (U p.1 p.2))

end Entropy

end NonLocalLib.Application.E7Fifth
