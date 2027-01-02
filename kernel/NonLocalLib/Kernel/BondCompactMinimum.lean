module

public import NonLocalLib.Kernel.BondMinimum
public import NonLocalLib.Kernel.SequenceSpan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A potential continuous only in the displacement topology
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.BondMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

variable {S : X →L[ℝ] Y} {ψ : X → ℝ} {c L θ : ℝ}

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def CompactThrough (J : X →L[ℝ] Z) :=
  ∀ (v : ℕ → X) {M : ℝ}, (∀ n, ‖v n‖ ≤ M) →
    ∃ z : Z, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => J (v (φ n))) atTop (𝓝 z)

def ContinuousThrough (J : X →L[ℝ] Z) (ψ : X → ℝ) :=
  ∀ (u : X) (v : ℕ → X), Tendsto (fun n => J (v n)) atTop (𝓝 (J u)) →
    Tendsto (fun n => ψ (v n)) atTop (𝓝 (ψ u))

variable [CompleteSpace X] {J : X →L[ℝ] Z}

theorem identify {v : ℕ → X} {w : X} {z : Z}
    (hw : ∀ y, Tendsto (fun n => ⟪v n,y⟫) atTop (𝓝 ⟪w,y⟫))
    (hz : Tendsto (fun n => J (v n)) atTop (𝓝 z)) : z = J w := by
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜:=ℝ),inner_sub_right]
  let f := innerSL ℝ (z - J w)
  exact sub_eq_zero.mpr (tendsto_nhds_unique ((f.continuous.tendsto _).comp hz)
    (weak_test hw (f.comp J)))

theorem compact_minimum (hc : 0 < c) (hS : ∀ u, c * ‖u‖ ^ 2 ≤ ‖S u‖ ^ 2)
    (hθ : θ < 1/2) (hψ : ∀ u, L - θ * ‖S u‖ ^ 2 ≤ ψ u) (b : StrongDual ℝ X)
    (hj : CompactThrough J) (hcont : ContinuousThrough J ψ) :
    ∃ u, ∀ y, potential S ψ b u ≤ potential S ψ b y := by
  obtain ⟨hb,v,M,hm,ht⟩ := minimizing hc hS hθ hψ b
  obtain ⟨z,φ,hφ,hz⟩ := hj v hm
  obtain ⟨u,σ,hσ,_,hw⟩ := SequenceSpan.weak_subsequence (v ∘ φ) (fun n => hm (φ n))
  have h := hz.comp hσ.tendsto_atTop
  rw [identify hw h] at h
  refine ⟨u,attain ((ht.comp hφ.tendsto_atTop).comp hσ.tendsto_atTop) hb hw ?_⟩
  intro r hr
  exact ((hcont u _ h).eventually (lt_mem_nhds hr)).frequently

end NonLocalLib.Kernel.BondMinimum
