module

public import NonLocalLib.Application.H7SidePowerShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From translation moduli to cell residuals of a fractional potential

Here rest denotes the identity minus the orthogonal projection to cell means. Only
ordinary first derivatives and half-cell translations occur in the grid hypotheses.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}

structure Grid (L : Direction i m) (T : Direction i n) (V : Submodule ℝ X) (h : ℝ) where
  size : h ∈ Ioc (0:ℝ) 1
  rest : H →ₗ[ℝ] H
  stable : ∀ u, rest (rest u) = rest u
  symmetric : ∀ x y, ⟪rest x,y⟫ = ⟪x,rest y⟫
  localize : ∀ u r, (∀ t ∈ Icc 0 h, ‖L.S.move t u-u‖ ≤ r) → ‖rest u‖ ≤ 2*r
  backward : ∀ u r, (∀ t ∈ Icc 0 h, ‖T.S.move t u-u‖ ≤ r) → ‖rest u‖ ≤ 2*r
  interpolate : ∀ u, ∃ v ∈ V, L.d (u-v) = rest (L.d u)
  slope : ∀ v ∈ V, h*‖L.d v‖ ≤ 3*‖L.S.move (h/2) (i v)-i v‖
  cell : ∀ v ∈ V, ‖rest (L.x (L.d v))‖ ≤ h*‖L.d v‖

theorem Slide.local_bound (S : Slide H) (hh : h ∈ Ioc (0:ℝ) 1)
    (hp : p ∈ Ioc (0:ℝ) 1) (u : H) (ht : t ∈ Icc 0 h) :
    ‖S.move t (S.potential p u) - S.potential p u‖ ≤ (2/p)*h^p*‖u‖ := by
  apply (S.potential_shift hp ht.1 _).trans
  rw [show (2/p)*h^p = 2*(h^p/p) by ring]
  have h₀ := hp.1
  have h₁ := ht.1
  have h₂ := hh.1
  gcongr
  exact ht.2

namespace Grid
variable (G : Grid L T V h)

theorem front (hp : p ∈ Ioc (0:ℝ) 1) (u : H) :
    ‖G.rest (L.S.potential p u)‖ ≤ (4/p)*h^p*‖u‖ :=
  (G.localize _ _ (fun _ => L.S.local_bound G.size hp u)).trans_eq (by ring)

theorem back (hp : p ∈ Ioc (0:ℝ) 1) (u : H) :
    ‖G.rest (T.S.potential p u)‖ ≤ (4/p)*h^p*‖u‖ :=
  (G.backward _ _ (fun _ => T.S.local_bound G.size hp u)).trans_eq (by ring)

theorem fractional_error (O : WeakForm a L T s c F) (w : X)
    (hz : G.rest (L.d w) = L.d w) :
    ‖L.frac O.order.2 w‖ ≤ (4/(1-s)) * h^(1-s) * ‖L.d w‖ := by
  have hp : 1-s ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr O.order.2,sub_le_self _ O.order.1.le⟩
  rw [L.frac_eq]
  have ht := hp.1
  have hh := G.size.1
  apply inner_estimate (by positivity)
  intro y
  rw [L.S.pairing O.paired hp.1]
  have hid := G.symmetric (L.d w) (T.S.potential (1-s) y)
  rw [hz] at hid
  rw [hid]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (G.back hp y) (norm_nonneg _)).trans_eq (by ring))

end Grid

end NonLocalLib.Application.H7.OneSided
