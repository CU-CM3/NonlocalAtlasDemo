module

public import NonLocalLib.Application.F4HarnackTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the high-point growth alternative

A small global high set and a bounded shifted tail force growth.
If a high point did not grow within four radii, the positive part of
the difference from that ceiling would cover most of the ball and
have small mass there, a contradiction.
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

variable {θ D N : ℝ}

def loss (n : ℕ) (b D : ℝ) := 1 + 2*b*4^(n+2)*D

theorem loss_pos (n : ℕ) (hb : 0 < b) (hd : 0 < D) : 0 < loss n b D := by
  unfold loss
  positivity

theorem amplified_source (hs : 0 < σ) (hr : 0 < r) (hr' : r ≤ 1)
    (hb : 0 < b) (hd : 0 < D) (hA : 0 < A) (hc : 0 ≤ C) (hc' : C ≤ A)
    (h : loss n b D*A ≤ θ/8*N*r^(n+2)) :
    (C+2*b*(amplify n r*(D*A)))*r^σ ≤ θ/8*N := by
  have hp := amplify_pos n hr
  refine (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hr.le hr' hs.le)).trans ?_
  apply (mul_le_mul_iff_left₀ (pow_pos hr (n+2))).mp
  have he : amplify n r * r^(n+2) = 4^(n+2) := by
    rw [amplify,div_pow,div_mul_cancel₀ _ (by positivity)]
  have hC := mul_le_of_le_one_right hc (show r^(n+2) ≤ 1 from pow_le_one₀ hr.le hr')
  unfold loss at h
  linarith [congrArg (fun z => 2*b*z*D*A) he]

theorem high_growth [NeZero n] (hsm : Small n a b s θ (V n/4))
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) (hσ : σ ∈ Ico s 2)
    (hθ : 0 < θ) (hA : 0 < A) (hc : 0 ≤ C) (hc' : C ≤ A)
    (hD : 0 < D) (hN : 2*A ≤ N)
    (hr : 0 < r) (hr' : r ≤ 1/8)
    (hu : Lower a b σ C (-u) (ball (0:X) 2)) (hn : ∀ z, 0 ≤ u z)
    (hx : ‖x‖ ≤ 1) (hx' : u x ≤ 2*A) (hdr : Drain σ (reverseGap u (2*A)) x (D*A))
    (hy : ‖y‖ + 4*r < 1) (hy' : N ≤ u y)
    (hsource : loss n b D*A ≤ θ/8*N*r^(n+2))
    (hm : volume.real (high u 0 1 (N/3)) ≤ r^n*V n/4) :
    ∃ w ∈ ball y (4*r), (1+θ/8)*N < u w := by
  by_contra! h
  have hb := ha.trans_le hab
  have hN' : 0 < N := by linarith
  let L := (1+θ/8)*N
  have hl : N ≤ L := le_mul_of_one_le_left hN'.le (by linarith)
  let F := reverseGap u L
  have hp : 0 ≤ amplify n r*(D*A) := mul_nonneg (amplify_pos n hr).le (by positivity)
  have hd : ball y (2*r) ⊆ ball (0:X) 2 := by
    intro z hz
    exact mem_ball.mpr (by linarith [dist_triangle z y 0,dist_zero_right y,mem_ball.mp hz])
  have hF : Lower a b σ C F (ball (0:X) 2) := reverse_lower hu L
  have hnon : ∀ z ∈ ball y (2*r), 0 ≤ F z := by
    intro z hz
    rw [show F = reverseGap u L from rfl,reverse_at]
    exact sub_nonneg.mpr (h _ (ball_subset_ball (by linarith) hz))
  have hB : ∀ z, F z ≤ L := fun z => by unfold F; rw [reverse_at]; linarith [hn z]
  have hcost : F y + (C + 2*b*(amplify n r * (D*A)))*r^σ ≤ θ*(N/3) := by
    unfold F L
    rw [reverse_at]
    have hh := amplified_source (hs.trans_le hσ.1) hr (by linarith) hb hD hA hc hc' hsource
    nlinarith
  have htail (z : X) (hz : z ∈ ball y (2*r)) : Drain σ F z (amplify n r * (D*A)) :=
    hdr.transport (by simpa using hu.meas.neg) ⟨hs.trans_le hσ.1,hσ.2⟩ hr hr' hx hx'
      (by linarith) hz (hN.trans hl) h
  have hf := hsm.local_test ha hab hs hσ hr hc hp (by positivity : 0 < N/3)
    hF hd hnon hB htail hcost
  refine mass_conflict (x := y) hr (high_finite u 0 1 (N/3)) (high_finite F y r (N/3)) ?_
    hm (by linarith)
  intro w hw
  by_cases hw' : N/3 < u w
  · exact Or.inl ⟨mem_ball.mpr (by
      linarith [dist_triangle w y 0,dist_zero_right y,mem_ball.mp hw]),hw'⟩
  refine Or.inr ⟨hw,?_⟩
  change N/3 < reverseGap u L w
  rw [reverse_at]
  linarith

#print axioms high_growth

end NonLocalLib.Application.F4.Weak
