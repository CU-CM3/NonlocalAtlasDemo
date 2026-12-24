module

public import NonLocalLib.Application.S08Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# S08 and S09 · Spatial consistency and a quadratic comparison function

Expansion is in the actual chord coordinates of the positive row. A
normal derivative vanishing at the projection costs one second-order
remainder after the quadratic shift. Barrier growth and the residual
are conclusions, not assumptions about either numerical solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S08.Moments
open NonLocalLib.Kernel.Boundary MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X] {x : X} {κ : X → Measure X}
  {z : Frame X} {q δ B A K : ℝ} {u φ : X → ℝ} {lap : ℝ}

/-- Local Taylor coefficients with fourth-order remainders. On rows
with nonzero drift, N is the normal derivative on the segment from x
to its Neumann projection. H is its derivative along that segment. -/
def LocalJet (μ : Measure X) (z : Frame X) (u : X → ℝ) (x : X) (lap δ A : ℝ) :=
  ∃ (c : Fin 8 → ℝ) (d : ℝ), (∀ i, |c i| ≤ A) ∧ lap = 2 * (c 1 + c 2) ∧
    (∀ᵐ y ∂μ, |u y - u x - poly z c d y| ≤ A * fourth z y) ∧
    (0 < z.F → ∃ N H : ℝ → ℝ, N 0 = d - z.b * (2*c 2) ∧ N z.b = 0 ∧
      (∀ r ∈ Icc 0 z.b, HasDerivWithinAt N (H r) (Icc 0 z.b) r) ∧
      ∀ r ∈ Icc 0 z.b, |H r - 2*c 2| ≤ A * δ)

/-- A bounded test function with the row increments of a squared
distance from one point lying outside on the Neumann side. -/
def Quadratic (μ : Measure X) (z : Frame X) (φ : X → ℝ) (x : X) (K : ℝ) :=
  ∃ a d : ℝ, |a| ≤ K ∧ (0 < z.F → d ≤ -2) ∧
    ∀ᵐ y ∂μ, φ y - φ x = a*z.p y + d*z.n y + z.p y^2 + (z.n y^2 - 2*z.b*z.n y)

lemma difference (h : Row (κ x) (fun _ _ => 1) u x) :
    Integrable (fun y => u y - u x) (κ x) := by
  simp only [Row, one_mul] at h
  simpa only [Pi.neg_def, neg_sub] using h.neg

lemma image (κ : X → Measure X) (u : X → ℝ) (x : X) :
    (∫ y, u y - u x ∂κ x) = -jump κ u x := by
  simp only [jump, diffusion, one_mul, ← integral_neg, neg_sub]

/-- The parameter multiplying the row error is independent of the horizon. -/
def factor (A B : ℝ) := 9*A*B+A

theorem consistency (h : Stencil (κ x) z q δ B) (ha : 0 ≤ A)
    (hu : Row (κ x) (fun _ _ => 1) u x)
    (j : LocalJet (κ x) z u x lap δ A) :
    |jump κ u x + q * lap| ≤ factor A B * weight z δ := by
  obtain ⟨c,d,hc,rfl,rem,normal⟩ := j
  have err := average_bound h ha hc (difference hu) rem
  rw [image] at err
  have hd : |d*z.F| ≤ A * weight z δ := by
    have hd0 : 0 ≤ δ := h.depth.1.trans h.depth.2
    rcases h.sign.eq_or_lt with zero|pos
    · rw [←zero, mul_zero, abs_zero]
      exact mul_nonneg ha (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one h.sign))
    obtain ⟨N,H,hN,he,der,osc⟩ := normal pos
    have j0 := segment h.depth.1 der osc
    rw [hN, he, sub_zero, show (0:ℝ) - (d - z.b * (2*c 2)) - z.b * (2*c 2) = -d by ring,
      abs_neg] at j0
    have h1 := j0.trans (mul_le_mul_of_nonneg_left h.depth.2 (mul_nonneg ha hd0))
    rw [abs_mul, abs_of_nonneg pos.le]
    unfold weight
    linarith [mul_le_mul_of_nonneg_right h1 pos.le, mul_nonneg ha (sq_nonneg δ)]
  unfold factor
  rw [abs_le] at hd err ⊢
  constructor <;> linarith

omit [MeasurableSpace X] in
lemma quadratic_poly (z : Frame X) (a d : ℝ) (y : X) :
    poly z ![a,1,1,0,0,0,0,0] d y =
      a*z.p y + d*z.n y + z.p y^2 + (z.n y^2 - 2*z.b*z.n y) := by
  simp [poly, Fin.sum_univ_succ, mode]
  ring

theorem contrast (h : Stencil (κ x) z q δ B) (hk : 1 ≤ K) (hs : 9*K*B*δ^2 ≤ 1)
    (row : Row (κ x) (fun _ _ => 1) φ x) (he : Quadratic (κ x) z φ x K) :
    1 + z.F ≤ -jump κ φ x := by
  obtain ⟨a,d,ha,hd,eq⟩ := he
  let c : Fin 8 → ℝ := ![a,1,1,0,0,0,0,0]
  have hk0 := zero_le_one.trans hk
  have hc : ∀ i, |c i| ≤ K := by
    intro i
    fin_cases i <;> simp [c, ha, hk, hk0]
  have rem : ∀ᵐ y ∂κ x, |φ y - φ x - poly z c d y| ≤ K * fourth z y := by
    filter_upwards [eq] with y hy
    unfold c
    rw [quadratic_poly, hy, sub_self, abs_zero]
    exact mul_nonneg hk0 (sq_nonneg _)
  have err := average_bound h hk0 hc (difference row) rem
  rw [image, show c 1 = 1 from rfl, show c 2 = 1 from rfl, abs_le] at err
  have drift : d*z.F ≤ -2*z.F := by
    rcases h.sign.eq_or_lt with zero|pos
    · rw [←zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hd pos) pos.le
  have small := mul_le_mul_of_nonneg_right hs (add_nonneg zero_le_one h.sign)
  unfold weight at err
  linarith [h.bounds.1]

end NonLocalLib.Application.S08.Moments
