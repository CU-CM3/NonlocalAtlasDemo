module

public import NonLocalLib.Application.F4InteriorRate
public import NonLocalLib.Application.F4InteriorSides
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, oscillation envelopes at every interior center

Each envelope records the range, both signed nonlocal tails and a
dimensionless source bound. The previous lemmas supply every step
of the induction from the two extremal viscosity inequalities.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

variable {θ q H : ℝ}

def Range (σ b C θ : ℝ) (u : X → ℝ) (x : X) (r H : ℝ) :=
  ∃ m M T : ℝ, Side σ u x r m T ∧ Side σ (-u) x r M T ∧
    m + M = -H ∧ 0 ≤ T ∧ (C+2*b*T)*r^σ ≤ θ/8*H

theorem Range.shrink [NeZero n] (h : Range σ b C θ u x r H)
    (hu : Lower a b σ C u (ball (0:X) 1)) (hv : Lower a b σ C (-u) (ball (0:X) 1))
    (hbnd : ∀ w, |u w| ≤ B) (hsm : Small n a b s θ (quota n))
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) (hσ : σ ∈ Ico s 2)
    (hr : 0 < r) (hC : 0 ≤ C) (hH : 0 < H) (hθ : 0 < θ)
    (hd : ball x r ⊆ ball (0:X) 1) (hq : Rate n b s θ q) :
    Range σ b C θ u x (r/16) (q*H) := by
  obtain ⟨m,M,T,hl,hh,hw,hT,hc⟩ := h
  let d := (1-q)*H
  let T' := T+d*P n s*(r/32)^(-σ)
  have hdrop : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hq.lt.le) hH.le
  have hsmall : d ≤ θ/8*H := mul_le_mul_of_nonneg_right hq.drop hH.le
  have hnew := hq.cost hs hσ (ha.trans_le hab) hθ hr hH hc
  have hP := P_pos n hs
  have hT' : 0 ≤ T' := by unfold T'; positivity
  have hsub : ball x (r/16) ⊆ ball x r := ball_subset_ball (by linarith)
  rcases improvement hl hh hu hv hbnd hsm ha hab hs hσ hr hC hT hH hw hd hc with low|high
  · exact ⟨m+d,M,T',
      hl.shrink hu.meas hs hσ hr hdrop le_rfl
        (fun w h' => by linarith [low w h']),
      hh.shrink hv.meas hs hσ hr hdrop (le_add_of_nonneg_right hdrop)
        (fun w h' => hh.bound w (hsub h')),
      by unfold d; linarith,hT',hnew⟩
  exact ⟨m,M+d,T',
    hl.shrink hu.meas hs hσ hr hdrop (le_add_of_nonneg_right hdrop)
      (fun w h' => hl.bound w (hsub h')),
    hh.shrink hv.meas hs hσ hr hdrop le_rfl (fun w h' => by linarith [high w h']),
    by unfold d; linarith,hT',hnew⟩

theorem Range.initial (hbnd : ∀ w, |u w| ≤ B) (hB : 2*B ≤ H)
    (hs : 0 < σ) (hC : 0 ≤ C) (hc : C ≤ θ/8*H) (b : ℝ) (x : X) :
    Range σ b C θ u x (1/2) H := by
  have hl (z : X) : -H/2 ≤ u z := by linarith [(abs_le.mp (hbnd z)).1]
  have hh (z : X) : -H/2 ≤ (-u) z := by
    rw [Pi.neg_apply]
    linarith [(abs_le.mp (hbnd z)).2]
  refine ⟨-H/2,-H/2,0,⟨fun w _ => hl w,fun w _ =>
    drain_zero (fun z => sub_nonneg.mpr (hl z)) σ w⟩,⟨fun w _ => hh w,fun w _ =>
    drain_zero (fun z => sub_nonneg.mpr (hh z)) σ w⟩,by ring,le_rfl,?_⟩
  rw [mul_zero,add_zero]
  exact (mul_le_of_le_one_right hC
    (Real.rpow_le_one (by norm_num) (by norm_num) hs.le)).trans hc

theorem ranges [NeZero n] (hu : Lower a b σ C u (ball (0:X) 1))
    (hv : Lower a b σ C (-u) (ball (0:X) 1)) (hbnd : ∀ w, |u w| ≤ B)
    (hsm : Small n a b s θ (quota n))
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) (hσ : σ ∈ Ico s 2)
    (hC : 0 ≤ C) (hH : 0 < H) (hθ : 0 < θ) (hB : 2*B ≤ H) (hc : C ≤ θ/8*H)
    (hq : Rate n b s θ q) (hx : x ∈ ball (0:X) (1/2)) (k : ℕ) :
    Range σ b C θ u x (ρ^k/2) (q^k*H) := by
  have hρ := rho_pos
  have hq' := hq.pos
  induction k with
  | zero =>
    rw [pow_zero,pow_zero,one_mul]
    exact Range.initial hbnd hB (hs.trans_le hσ.1) hC hc _ _
  | succ k ih =>
    have hd : ball x (ρ^k/2) ⊆ ball (0:X) 1 := by
      intro z hz
      exact mem_ball.mpr (by
        linarith [dist_triangle z x 0,mem_ball.mp hx,mem_ball.mp hz,
          show ρ^k ≤ 1 from pow_le_one₀ hρ.le rho_lt.le])
    have hh := ih.shrink hu hv hbnd hsm ha hab hs hσ (by positivity) hC
      (by positivity) hθ hd hq
    rw [show ρ^(k+1)/2 = ρ^k/2/16 by rw [pow_succ]; unfold ρ; ring,
      pow_succ' q,mul_assoc]
    exact hh

theorem Range.oscillation (h : Range σ b C θ u x r H)
    (hr : 0 < r) (hy : dist x y < r) : |u x - u y| ≤ H := by
  obtain ⟨m,M,T,hl,hh,hw,_⟩ := h
  have hx := mem_ball_self (x := x) hr
  have hy' : y ∈ ball x r := mem_ball.mpr (by rwa [dist_comm])
  have hx' := hh.bound x hx
  have hy'' := hh.bound y hy'
  simp only [Pi.neg_apply] at hx' hy''
  rw [abs_le]
  constructor <;> linarith [hl.bound _ hx,hl.bound _ hy']

#print axioms ranges

end NonLocalLib.Application.F4.Weak
