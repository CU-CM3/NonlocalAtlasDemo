module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasBasis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Variation of the gradient of the sampling density
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {x : Vec d} {v φ f γ : Vec d → ℝ} {h δ K : ℝ}
    {A L R T J U F D₁ : ℝ}

structure Density (f : Vec d → ℝ) (x : Vec d) (h F D₁ : ℝ) : Prop where
  bounds : 0 ≤ F ∧ 0 ≤ D₁
  val : |f x| ≤ F
  first : 2*‖D f x‖ ≤ F
  diff : ∀ y ∈ ball x (2*h), DifferentiableAt ℝ f y
  mod : ∀ y ∈ ball x (2*h), 2*‖D f y-D f x‖ ≤ D₁

theorem dual_bound (h1 : 2*‖D v x‖ ≤ L) {z : Vec d} (hz : ‖z‖ < 2) :
    |linear (gradAt v x) z| ≤ L := by
  rw [lin_grad,← Real.norm_eq_abs]
  exact ((D v x).le_opNorm z).trans (by nlinarith [norm_nonneg (D v x)])

theorem density (hh : 0 < h) (hf : Density f x h F D₁) :
    Multiplier x h f (gradAt f x) F F D₁ := by
  have h0 := mem_ball_self (x:=x) (show 0 < 2*h by positivity)
  refine ⟨⟨hf.bounds.1,hf.bounds⟩,hf.val,basis_bound (by linarith [hf.first,norm_nonneg (D f x)]),
    fun _ hy => dual_bound hf.first (displace hh hy).1,?_⟩
  intro y hy
  let r (z : Vec d) := f z - D f x z
  have hd (z : Vec d) (hz : z ∈ ball x (2*h)) : HasFDerivAt r (D f z-D f x) z :=
    (hf.diff z hz).hasFDerivAt.sub (D f x).hasFDerivAt
  have he (z : Vec d) (hz : z ∈ ball x (2*h)) : ‖fderiv ℝ r z‖ ≤ D₁/2 := by
    rw [(hd z hz).fderiv]
    linarith [hf.mod z hz]
  have hb := (convex_ball x (2*h)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd z hz).differentiableAt) he h0 (mem_ball.mpr hy)
  have hv : h*linear (gradAt f x) (delta h x y) = D f x (y-x) := by
    rw [lin_grad,← smul_eq_mul,← map_smul,delta,smul_inv_smul₀ hh.ne']
  rw [hv,map_sub,show f y-f x-(D f x y-D f x x) = r y-r x by unfold r; ring,
    ← Real.norm_eq_abs]
  rw [dist_eq_norm] at hy
  exact hb.trans (by nlinarith [hf.bounds.2])

end NonLocalLib.Application.G8.Debias
