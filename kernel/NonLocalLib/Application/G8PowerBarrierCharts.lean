module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierInterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# G8 · uniform interior balls from Lipschitz graph charts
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

variable {Ω : Set (Vec d)} {M a : ℝ} {μ : Measure (Vec d)}

/-- A graph chart in the direction v. The function q is vertical height
minus the graph height. It is Lipschitz and increases at unit speed in v. -/
def LipschitzBoundary (Ω : Set (Vec d)) :=
  ∀ o ∈ frontier Ω, ∃ r > 0, ∃ v : Vec d, ‖v‖ = 1 ∧
    ∃ L : ℝ, 1 ≤ L ∧ ∃ q : Vec d → ℝ,
      (∀ x ∈ ball o r, x ∈ Ω ↔ 0 < q x) ∧
      (∀ x ∈ ball o r, ∀ y ∈ ball o r, |q y-q x| ≤ L*dist y x) ∧
      ∀ x ∈ ball o r, ∀ t : ℝ, x+t • v ∈ ball o r → q (x+t • v) = q x+t

def Piece (Ω S : Set (Vec d)) (κ : ℝ) :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x ∈ S, x ∈ Ω →
    ∃ y, ball y (κ*h/2) ⊆ Ω ∩ ball x (h/8)

theorem local_chart (hΩ : LipschitzBoundary Ω) (ho : o ∈ frontier Ω) :
    ∃ r > 0, ∃ κ > 0, Piece Ω (ball o r) κ := by
  obtain ⟨r,hr,v,hv,L,hL,q,hq,hl,hdir⟩ := hΩ o ho
  let a := min (1/16:ℝ) (r/8)
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1/16 := min_le_left _ _
  have ha₂ : a ≤ r/8 := min_le_right _ _
  have hL' : 0 < L := by linarith
  have he : a/L ≤ a := div_le_self ha.le hL
  refine ⟨r/2,by positivity,a/L,by positivity,?_⟩
  intro h hh hh' x hx hx'
  let y := x+(a*h) • v
  have hy : dist y x = a*h := by
    rw [dist_eq_norm,show y-x = (a*h) • v by unfold y; abel,norm_smul,hv,
      Real.norm_of_nonneg (by positivity),mul_one]
  have ht : a*h ≤ a := mul_le_of_le_one_right ha.le hh'
  have hx₀ := mem_ball.mp hx
  have hx₁ : x ∈ ball o r := mem_ball.mpr (by linarith)
  have hy₁ : y ∈ ball o r := mem_ball.mpr (by linarith only [hx₀,hy,ht,ha₂,hr,dist_triangle y x o])
  have hy₂ : q y = q x+a*h := hdir x hx₁ _ hy₁
  refine ⟨y,?_⟩
  intro z hz
  have hz₀ := mem_ball.mp hz
  have hz₁ : dist z x < 2*a*h := by
    linarith only [hz₀,hy,dist_triangle z y x,mul_le_mul_of_nonneg_right he hh.le,mul_pos ha hh]
  have hz₂ : z ∈ ball o r :=
    mem_ball.mpr (by linarith only [hz₁,dist_triangle z x o,hx₀,ht,ha₂,hr])
  refine ⟨(hq z hz₂).mpr ?_,mem_ball.mpr (by
    linarith only [hz₁,mul_le_mul_of_nonneg_right ha₁ hh.le])⟩
  have hc := mul_lt_mul_of_pos_left hz₀ hL'
  rw [show L*(a/L*h/2) = a*h/2 by field_simp] at hc
  linarith only [hc,(abs_le.mp (hl y hy₁ z hz₂)).1,hy₂,(hq x hx₁).mp hx',mul_pos ha hh]

end NonLocalLib.Application.G8.PowerBarrier
