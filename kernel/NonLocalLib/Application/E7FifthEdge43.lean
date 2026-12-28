module

public import NonLocalLib.Application.E7FifthFatou43
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Convergence of both the endpoint entropy and the mass

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
Use the stated common exponential control at the chosen endpoint.
The proof derives a dominating function from that envelope; no
logarithmic tail bound needs to be supplied.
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

structure Edge (A a : ℝ) (Q : ℕ → E → ℝ) (u : E → ℝ) : Prop where
  bound : ∀ i, ∀ᵐ x, 0 ≤ Q i x ∧ Q i x ≤ expBound A a x
  limit : ∀ᵐ x, Tendsto (fun i => Q i x) atTop (𝓝 (u x))

def plain (u : E → ℝ) := ∫ x, u x * log (u x)

theorem Edge.entropy_tendsto (he : Edge A a Q u) (hA : 0 < A) (ha : 0 < a)
    (hm : Tendsto m atTop (𝓝 0)) (hp : ∀ i, 0 < m i) (h₁ : ∀ i, m i ≤ 1)
    (hi : ∀ i, Integrable (fun x => entropy (m i) (Q i x))) :
    Tendsto (fun i => total (m i) (Q i)) atTop (𝓝 (plain u)) := by
  refine entropy_limit hm he.limit (fun i => (hi i).aestronglyMeasurable)
    (majorant_int A ha) ?_
  intro i
  filter_upwards [he.bound i] with x hx
  exact bound_at (u:=Q i) hA ha (hp i) (h₁ i) hx.1 hx.2

theorem Edge.mass_tendsto (he : Edge A a Q u) (ha : 0 < a)
    (hi : ∀ i, Integrable (Q i)) :
    Tendsto (fun i => ∫ x, Q i x) atTop (𝓝 (∫ x, u x)) := by
  refine tendsto_integral_of_dominated_convergence (expBound A a)
    (fun i => (hi i).aestronglyMeasurable)
    ((exponential_int E ha).const_mul A) ?_ he.limit
  intro i
  filter_upwards [he.bound i] with x hx
  exact (Real.norm_of_nonneg hx.1).le.trans hx.2

omit [Nontrivial E] in
theorem Edge.upper (he : Edge A a Q u) (h : ∀ i, ∀ᵐ x, Q i x ≤ L) :
    ∀ᵐ x, u x ≤ L := by
  filter_upwards [he.limit,ae_all_iff.mpr h] with x hx hx'
  exact le_of_tendsto' hx hx'

#print axioms Edge.entropy_tendsto

end Entropy

end NonLocalLib.Application.E7Fifth
