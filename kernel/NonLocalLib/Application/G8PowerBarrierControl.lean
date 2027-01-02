module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierRegion
public import NonLocalLib.Application.G8PowerBarrierInside
public import NonLocalLib.Application.G8PowerBarrierExistence
public import NonLocalLib.Application.G8PowerBarrierMaximum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · small and large bandwidth estimates at all vertices
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable [Fintype ι]

variable {N : ℕ} {M C t A m c : ℝ}

def Control (z : ℕ → Vec d) (L : ι → Vec d) (g : ι → ℝ) (i : ι) (n : ℕ)
    (η : ℝ → ℝ) (h : ℝ) (γ : Vec d → ℝ) (α β M C : ℝ) :=
  ∀ ζ, ζ ≠ ⊤ → ENNReal.ofReal (1+h^(-α)) ≤ ζ → ∀ u,
    Barrier.solves z L g n η h (capped L γ ζ) u → bounded z L n u M →
    ∀ k, |u (node z L n k) - g i| ≤ C*(dist (node z L n k) (L i)^β + residual n h α)

theorem small (H : Local L i γ f R p α b F D)
    (hη : Radial η B) (hη' : Voids.Profile η) (hβ : 0 < β)
    (hh : 0 < h) (hn : 0 < n) (hN : 1 ≤ (N:ℝ)) (hr : 2*N*h ≤ R)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hm : 0 ≤ m) (hc : 0 < c)
    (he : ∀ ζ, ∀ u : Vec d → ℝ,
      Voids.Minimizes z L g n d η h (capped L γ ζ) u →
      Voids.graph z L n d η h (capped L γ ζ) u ≤ ENNReal.ofReal m)
    (hd : Dense z n (L i) h N c) (hs : Strict z L i n η h γ α β δ N)
    (hC : outer M δ β ≤ C) (hC' : innerCost N m c p α ≤ C) :
    Control z L g i n η h γ α β M C := by
  intro ζ hf hz u hu hb k
  have he' := he ζ u (Barrier.harmonic_min hη' hh (Barrier.finite_cap γ hf) hu)
  have hi := inside H hη' hN hh hr hz hn hc hd hm he' (g := g) (hu.1 i)
  have ht : 0 ≤ innerCost N m c p α * residual n h α := by
    unfold innerCost residual Barrier.constant
    positivity
  have h := maximum hη hh hβ hδ hM hu hb ht hi (hs ζ hz) k
  rw [mul_add]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hC (by positivity))
    (mul_le_mul_of_nonneg_right hC' (by unfold residual; positivity)))

theorem large (ha : 0 ≤ α) (ht : 0 < t) (hh : t ≤ h) (hn : 0 < n)
    (hM : 0 ≤ M) (hC : 2*M / t^((1:ℝ)+α/2) ≤ C) (β : ℝ) :
    Control z L g i n η h γ α β M C := by
  intro ζ _ _ u hu hb k
  have hg : |g i| ≤ M := by rw [← hu.1 i]; exact hb (.inr i)
  have hn' : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have he : t^((1:ℝ)+α/2) ≤ residual n h α := by
    simpa [residual] using mul_le_mul hn' (Real.rpow_le_rpow ht.le hh
      (show 0 ≤ (1:ℝ)+α/2 by positivity)) (by positivity) (Real.sqrt_nonneg _)
  have hp : 0 ≤ C := (by positivity : 0 ≤ 2*M/t^((1:ℝ)+α/2)).trans hC
  have hm := (div_le_iff₀ (by positivity : 0 < t^((1:ℝ)+α/2))).mp hC
  apply (abs_sub _ _).trans
  apply (add_le_add (hb k) hg).trans
  rw [← two_mul]
  exact hm.trans (mul_le_mul_of_nonneg_left
    (he.trans (le_add_of_nonneg_left (Real.rpow_nonneg dist_nonneg _))) hp)

end NonLocalLib.Application.G8.PowerBarrier
