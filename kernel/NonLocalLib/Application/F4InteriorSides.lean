module

public import NonLocalLib.Application.F4InteriorDebt
public import NonLocalLib.Application.F4InteriorSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, a one-sided oscillation improvement

The upper and lower barriers are tracked in the same way by applying
the signed lower estimate to u and to its negative. The two small high
sets cannot cover the target ball.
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

variable {a b σ s C T r R t A B m : ℝ} {u v q : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

variable {M θ η q' d H : ℝ}

structure Side (σ : ℝ) (u : X → ℝ) (x : X) (r m T : ℝ) : Prop where
  bound : ∀ z ∈ ball x r, m ≤ u z
  drain : ∀ z ∈ ball x (r/2), Drain σ (liftBy u m) z T

theorem Lower.lift (h : Lower a b σ C u (ball (0:X) R)) (m : ℝ) :
    Lower a b σ C (liftBy u m) (ball 0 R) := by
  have he : recenter u 0 m = liftBy u m := by ext z; simp [recenter,liftBy]
  rw [← he]
  exact h.recentered (Subset.refl _) _

theorem high_finite (u : X → ℝ) (x : X) (r t : ℝ) : vol (high u x r t) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_left measure_ball_ne_top

theorem mass_conflict {E F : Set X} (hr : 0 < r) (hE : vol E ≠ ⊤) (hF : vol F ≠ ⊤)
    (hc : ball x r ⊆ E ∪ F)
    (h₁ : volume.real E ≤ r^n*V n/4) (h₂ : volume.real F ≤ r^n*V n/4) : False := by
  have h := (measureReal_mono hc (measure_union_ne_top hE hF)).trans (measureReal_union_le _ _)
  rw [ball_mass _ hr] at h
  linarith [mul_pos (pow_pos hr n) (V_pos n)]

def quota (n : ℕ) := V n / (4*2^n)

theorem quota_pos (n : ℕ) : 0 < quota n := by have hv := V_pos n; unfold quota; positivity

theorem Side.high_mass [NeZero n] (h : Side σ u x r m T)
    (hu : Lower a b σ C u (ball (0:X) 1)) (hbnd : ∀ w, u w ≤ B)
    (hsm : Small n a b s θ (quota n))
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) (hσ : σ ∈ Ico s 2)
    (hr : 0 < r) (hC : 0 ≤ C) (hT : 0 ≤ T) (hH : 0 < H)
    (hd : ball x r ⊆ ball (0:X) 1)
    (hsource : (C+2*b*T)*r^σ ≤ θ/8*H)
    (hy : y ∈ ball x (r/16)) (hlow : u y ≤ m + θ/8*H) :
    volume.real (high (liftBy u m) y (r/8) (H/3)) ≤ (r/16)^n*V n/4 := by
  have hb := ha.trans_le hab
  have hinside : ball y (2*(r/8)) ⊆ ball x (r/2) := by
    intro w hw
    exact mem_ball.mpr (by linarith [dist_triangle w y x,mem_ball.mp hw,mem_ball.mp hy])
  have hinside' := hinside.trans (ball_subset_ball (show r/2 ≤ r by linarith))
  have hh : liftBy u m y + (C+2*b*T)*(r/8)^σ ≤ θ*(H/3) := by
    have hs' := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (show r/8 ≤ r by linarith) (hs.trans_le hσ.1).le)
      (show 0 ≤ C+2*b*T by positivity)
    have hz : 0 ≤ (C+2*b*T)*(r/8)^σ := by positivity
    unfold liftBy
    linarith
  refine (hsm.local_test ha hab hs hσ (by positivity) hC hT (by positivity)
    (hu.lift m) (hinside'.trans hd)
    (fun w hw => sub_nonneg.mpr (h.bound w (hinside' hw)))
    (fun w => sub_le_sub (hbnd w) (le_refl m)) (fun w hw => h.drain w (hinside hw)) hh).trans_eq ?_
  rw [quota,show r/16 = r/8/2 by ring,div_pow (r/8) 2]
  ring

theorem improvement [NeZero n] (h : Side σ u x r m T) (h' : Side σ (-u) x r M T)
    (hu : Lower a b σ C u (ball (0:X) 1)) (hv : Lower a b σ C (-u) (ball (0:X) 1))
    (hbnd : ∀ w, |u w| ≤ B) (hsm : Small n a b s θ (quota n))
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) (hσ : σ ∈ Ico s 2)
    (hr : 0 < r) (hC : 0 ≤ C) (hT : 0 ≤ T) (hH : 0 < H)
    (hwidth : m+M = -H) (hd : ball x r ⊆ ball (0:X) 1)
    (hsource : (C+2*b*T)*r^σ ≤ θ/8*H) :
    (∀ z ∈ ball x (r/16), m+θ/8*H ≤ u z) ∨
    (∀ z ∈ ball x (r/16), M+θ/8*H ≤ (-u) z) := by
  by_contra! hbad
  obtain ⟨⟨y,hy,hy'⟩,z,hz,hz'⟩ := hbad
  have hl := h.high_mass hu (fun _ => (le_abs_self _).trans (hbnd _))
    hsm ha hab hs hσ hr hC hT hH hd hsource hy hy'.le
  have hh := h'.high_mass hv (fun w => (neg_le_abs (u w)).trans (hbnd w))
    hsm ha hab hs hσ hr hC hT hH hd hsource hz hz'.le
  refine mass_conflict (x := x) (by positivity) (high_finite _ _ _ _) (high_finite _ _ _ _)
    ?_ hl hh
  intro w hw
  by_cases hlow : H/3 < liftBy u m w
  · exact Or.inl ⟨mem_ball.mpr (by linarith [dist_triangle w x y,dist_comm y x,mem_ball.mp hw,mem_ball.mp hy]),hlow⟩
  refine Or.inr ⟨mem_ball.mpr (by linarith [dist_triangle w x z,dist_comm z x,mem_ball.mp hw,mem_ball.mp hz]),?_⟩
  change H/3 < -u w - M
  unfold liftBy at hlow
  linarith

theorem Side.shrink [NeZero n] (h : Side σ u x r m T) (hu : Measurable u)
    (hs : 0 < s) (hσ : σ ∈ Ico s 2) (hr : 0 < r) (hd : 0 ≤ d)
    (hM : M ≤ m + d) (hnew : ∀ z ∈ ball x (r/16), M ≤ u z) :
    Side σ u x (r/16) M (T+d*P n s*(r/32)^(-σ)) := by
  refine ⟨hnew,?_⟩
  intro w hw
  have hw' : w ∈ ball x (r/2) := ball_subset_ball (by linarith) hw
  refine (h.drain w hw').increase hu hs hσ (by positivity) hM hd ?_
  intro z hz
  exact hnew _ (mem_ball.mpr (by
    linarith [dist_triangle z w x,mem_closedBall.mp hz,mem_ball.mp hw]))

#print axioms improvement
#print axioms Side.shrink

end NonLocalLib.Application.F4.Weak
