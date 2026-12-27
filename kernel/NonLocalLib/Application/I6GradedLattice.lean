module

public import NonLocalLib.Application.I6GradedFully
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ordinary Sobolev lattice, the zero trace form domain and box data

Here G denotes H¹ with its usual norm and T the trace lattice. The
norm bounds for min and max express the ordinary Sobolev lattice
property. The low-order embedding uses the first case of (2.3). No
projection or spectral estimates on an optimizer are assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {X F E G T : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    [AddCommGroup T] [Module ℝ T] [Lattice T]
    {B : Base (Lp ℝ 2 ν) F}


structure LatticeData (B : Base (Lp ℝ 2 ν) F)
    (G T : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    [AddCommGroup T] [Module ℝ T] [Lattice T] where
  val : G →ₗ[ℝ] Lp ℝ 2 ν
  trace : G →ₗ[ℝ] T
  form : F →ₗ[ℝ] G
  val_sup : ∀ w v, ∀ᵐ x ∂ν, val (w ⊔ v) x = max (val w x) (val v x)
  val_inf : ∀ w v, ∀ᵐ x ∂ν, val (w ⊓ v) x = min (val w x) (val v x)
  norm_sup : ∀ w v : G, ‖w ⊔ v‖^2 ≤ ‖w‖^2 + ‖v‖^2
  norm_inf : ∀ w v : G, ‖w ⊓ v‖^2 ≤ ‖w‖^2 + ‖v‖^2
  trace_sup : ∀ w v, trace (w ⊔ v) = trace w ⊔ trace v
  trace_inf : ∀ w v, trace (w ⊓ v) = trace w ⊓ trace v
  image : ∀ w, val (form w) = B.inc w
  zero : ∀ w, trace (form w) = 0
  A : ℝ
  nonneg : 0 ≤ A
  incl : ∀ w, ‖form w‖^2 ≤ A*‖w‖^2
  ker : ∀ w, trace w = 0 → ∃ v, form v = w ∧ ‖v‖^2 ≤ A*‖w‖^2
  lower : ∀ t ∈ Ioo (0:ℝ) (1/2), ∃ C, 0 ≤ C ∧ ∀ w, B.sob t (val w) (C*‖w‖)

namespace LatticeData
variable (L : LatticeData B G T) {w : G}

def clamp (lo hi q : G) := (lo ⊔ q) ⊓ hi

theorem clamp_trace (lo hi : G) (q : F) :
    L.trace (clamp lo hi (L.form q)) = L.trace (clamp lo hi 0) := by
  simp only [clamp,L.trace_inf,L.trace_sup,L.zero,map_zero]

theorem clamp_zero (lo hi : G) (sign : L.trace lo ≤ 0 ∧ 0 ≤ L.trace hi) :
    L.trace (clamp lo hi 0) = 0 := by
  rw [clamp,L.trace_inf,L.trace_sup,map_zero,sup_eq_right.mpr sign.1,inf_eq_left.mpr sign.2]

theorem from_boundary (hs : s ∈ Ioo (0:ℝ) 1)
    (sign : s ≤ 1/2 → L.trace w = 0) : ∃ C, 0 ≤ C ∧ B.sob (1-s) (L.val w) (C*‖w‖) := by
  rcases le_or_gt s (1/2) with small|large
  · obtain ⟨v,hv,h⟩ := L.ker w (sign small)
    have h₁ : ‖v‖ ≤ Real.sqrt L.A * ‖w‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt L.nonneg]
      exact h
    have hv' := (B.sob_energy v).mono h₁
    rw [← L.image,hv] at hv'
    have h' := hv'.embed_le (by linarith [hs.1] : 1-s ≤ 1)
    exact ⟨_,mul_nonneg (B.embed_pos _).le (Real.sqrt_nonneg _),by rwa [mul_assoc]⟩
  obtain ⟨C,hc,h⟩ := L.lower (1-s) ⟨by linarith [hs.2],by linarith⟩
  exact ⟨C,hc,h w⟩

end LatticeData

end NonLocalLib.Application.I6.Graded
