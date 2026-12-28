module

public import NonLocalLib.Application.I4FifthAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Recovering a continuous potential from a single measurement

The quotient below uses g = q u, obtained as the negative of the
fractional source. Its limit needs no pointwise value of u.
The measurable-set assertion is restricted to sets containing a
nonempty open subset up to null sets.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I4.Exterior
open NonLocalLib.Kernel RadialDerivative FractionalObservation I3.Moment I3.Exterior Optimality

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

open Metric

variable {W₁ W₂ : Set (Space n)} {u v f g k : Data (Space n)}
    {q p : Space n → ℝ}

-- claim: I4-t3@1
/-- A vanishing set containing a nonempty open region up to null sets
forces the entire field to vanish. Arbitrary positive-measure sets are
not covered by this argument. -/
theorem open_portion [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (ht : Solution s U q f u g) (ho : IsOpen W) (hne : W.Nonempty) (hw : W ⊆ U)
    {A : Set X} (ha : ∀ᵐ x ∂volume, x ∈ W → x ∈ A)
    (hz : ∀ᵐ x ∂volume, x ∈ A → field s u x = 0) : u = 0 := by
  by_contra hn
  apply ht.nonvanishing hs hs' hn ho hne hw
  filter_upwards [ha,hz] with x hx he hy
  exact he (hx hy)

-- claim: I4-t1@1
/-- On the continuous-potential branch the same single exterior measurement
forces the same state and potential. The interior value is the limit of
square-mass ratios using any load representing the measured state's
negative fractional Laplacian on the interior. -/
theorem single [NeZero n] (hs : 0 < s) (hs' : s < 1) (ho : IsOpen U)
    (hd : Disjoint U W₁) (he : Disjoint U W₂) (hw : IsOpen W₂) (hne : W₂.Nonempty)
    (hf : f ∈ space s W₁) (hn : f ≠ 0) (ht : Solution s U q f u g)
    (hq : ContinuousOn q U) :
    (∀ p : X → ℝ, ContinuousOn p U → ∀ v k : Data X, Solution s U p f v k →
      observe s W₂ u = observe s W₂ v → u = v ∧ EqOn q p U) ∧
    (∀ k : Data X, (∀ φ : 𝓢(X,ℂ), Test U φ → Pair k φ = -realize (-s) (laplace s u) φ) →
      ∀ x ∈ U, Tendsto (fun r => average s u k (ball x r)) (𝓝[>] 0) (𝓝 (q x))) := by
  have hne' := nontrivial_state hs.le hd hf hn ht.trace
  have hr : ∀ k : Data X, (∀ φ : 𝓢(X,ℂ), Test U φ →
      Pair k φ = -realize (-s) (laplace s u) φ) →
      ∀ x ∈ U, Tendsto (fun r => average s u k (ball x r)) (𝓝[>] 0) (𝓝 (q x)) := by
    intro k hk x hx
    have heq := recover_load (g:=k) (k:=g) ho fun φ hφ =>
      (hk φ hφ).trans (ht.equation φ hφ).symm
    have hl : Solution s U q f u k := by
      refine ⟨ht.trace,?_,hk⟩
      filter_upwards [heq,ht.load] with y hy hy' hu
      exact (hy hu).trans (hy' hu)
    exact hl.recover hs hs' hne' ho hx (hq x hx)
  refine ⟨?_,hr⟩
  intro p hp v k hv hm
  obtain rfl := same_state hs hs' hw hne he ht.trace hv.trace hm
  refine ⟨rfl,?_⟩
  intro x hx
  exact tendsto_nhds_unique (hr k hv.equation x hx) (hv.recover hs hs' hne' ho hx (hp x hx))

#print axioms open_portion
#print axioms single

end NonLocalLib.Application.I4.Exterior
