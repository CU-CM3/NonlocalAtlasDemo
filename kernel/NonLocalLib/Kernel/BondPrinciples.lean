module

public import NonLocalLib.Kernel.BondMinimum
public import NonLocalLib.Kernel.BondConvexMinimum
public import NonLocalLib.Kernel.BondTwoMinima
public import NonLocalLib.Kernel.BondStationary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Nonlinear minimum principles on a physical energy

The energy and its first variation are specified by identities on
the entire test space. A compactness premise is needed only in the
nonconvex branch.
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
  [CompleteSpace X]

def minimizes (e : X → ℝ) (p : X → ℝ) (b : StrongDual ℝ X) (x : X) :=
  ∀ y, e x / 2 + p x - b x ≤ e y / 2 + p y - b y

theorem principles (S : X →L[ℝ] Y) (J : X →L[ℝ] Z)
    (e : X → ℝ) (a : X → X → ℝ) (hs : ∀ u, ‖S u‖ ^ 2 = e u)
    (ha : ∀ u v, ⟪S u,S v⟫ = a u v)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ ‖S u‖ ^ 2)
    (b : StrongDual ℝ X) (ψ : X → ℝ) (L θ : ℝ)
    (hθ : θ < 1 / 2) (hl : ∀ u, L - θ * e u ≤ ψ u)
    (P : Prop) (hk : P → CompactThrough J) :
    (P → ContinuousThrough J ψ → ∃ u, minimizes e ψ b u) ∧
    (ConvexOn ℝ univ ψ → (∃ B, ∀ᶠ x in 𝓝 0, ψ x ≤ B) → ∃! u, minimizes e ψ b u) ∧
    ∀ u, minimizes e ψ b u → ∀ (v : X) (D : ℝ),
      HasDerivAt (fun t : ℝ => ψ (u + t • v)) D 0 → a u v + D = b v := by
  obtain ⟨c,hc,hS⟩ := h
  have hp (u) : L - θ * ‖S u‖ ^ 2 ≤ ψ u := by rw [hs]; exact hl u
  have hm (u : X) : minimizes e ψ b u ↔ ∀ y, potential S ψ b u ≤ potential S ψ b y := by
    simp only [minimizes,potential,hs]
  refine ⟨?_,?_,?_⟩
  · intro hr ht
    obtain ⟨u,hu⟩ := compact_minimum (S:=S) hc hS hθ hp b (hk hr) ht
    exact ⟨u,(hm u).mpr hu⟩
  · intro hcv hb
    obtain ⟨u,hu,hun⟩ := convex_minimum (S:=S) hc hS hθ hp b hcv hb
    exact ⟨u,(hm u).mpr hu,fun y hy => hun y ((hm y).mp hy)⟩
  intro u hu v D hd
  rw [← ha]
  exact variation ((hm u).mp hu) hd

theorem two_physical (S : X →L[ℝ] Y) (J : X →L[ℝ] Z) (e : X → ℝ)
    (hs : ∀ u, ‖S u‖ ^ 2 = e u)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ ‖S u‖ ^ 2)
    (hk : CompactThrough J) (hn : ∃ v, J v ≠ 0) :
    ∃ (p : X → ℝ) (K : ℝ), (∀ u, -K ≤ p u ∧ p u ≤ 0) ∧
      ContinuousThrough J p ∧ ContDiff ℝ ⊤ p ∧
      ∃ u, u ≠ -u ∧ minimizes e p 0 u ∧ minimizes e p 0 (-u) := by
  obtain ⟨c,hc,hS⟩ := h
  obtain ⟨v,hv⟩ := hn
  simpa only [minimizes,potential,hs] using two_minima (S:=S) hc hS hk v hv

end NonLocalLib.Kernel.BondMinimum
