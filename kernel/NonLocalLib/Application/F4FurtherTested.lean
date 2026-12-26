module

public import NonLocalLib.Application.F4FurtherExcess
public import NonLocalLib.Application.F4FurtherAnnulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, testing before selecting the scale

The constant below is independent of the order σ in the complete
range s ≤ σ < 2. The viscosity test is chosen after a strictly
positive lower cutoff for the finite annulus argument is known.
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


open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable [NeZero n] {a b s σ p δ R c : ℝ} {x y z : Space n} {u : Space n → ℝ}

def budget (n : ℕ) (b s : ℝ) := 2 + 6*b*polarCost n s

theorem budget_pos (n : ℕ) [NeZero n] (hb : 0 < b) (hs : 0 < s) : 0 < budget n b s := by
  have hh := polarCost_pos n hs
  unfold budget
  positivity

omit [NeZero n] in
theorem Contact.test_inequality (h : Contact p u y c x)
    (hu : Supersolution a b σ 1 12 u) (hδ : 0 < δ)
    (hδ' : closedBall x δ ⊆ ball (0:X) 12) :
    extremal a b σ (test p u x y c δ) x ≤ 1 := by
  have hx : x ∈ ball (0:X) 12 := by simpa using h.loc
  refine hu.lower _ hx _ hδ hδ' _ (strict_smooth p x y c).contDiffOn ?_ ?_
  · simp [strictSlide,h.touch]
  intro w _ hw
  have hq := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
  unfold strictSlide
  linarith [h.below w]

theorem Contact.excess_bound (h : Contact p u y c x)
    (hu : Supersolution a b σ 1 12 u) (hb : 0 < b)
    (hs : 0 < s) (hσ : s ≤ σ) (hσ' : σ < 2) (hδ : 0 < δ)
    (hδ' : closedBall x δ ⊆ ball (0:X) 12) (hp : 1 ≤ p)
    (hR : 0 < R) (hR' : R ≤ 1) (hrel : 2*p*R^2 = 1) :
    Integrable (excess a b σ p R u x y c δ) ∧
    (2-σ) * (∫ z, excess a b σ p R u x y c δ z) ≤ budget n b s * G p x * p * R^(2-σ) := by
  have hq := (strict_smooth p x y c).contDiffOn (s := closedBall x δ)
  have hi := integrable_lower (hs.trans_le hσ) hσ' (patch_data hu.data hq)
    (patch_smooth hq hδ u) a b
  have hj := ((bill_integral (n := n) (p := p) (hs.trans_le hσ) hσ' hR).1).const_mul
    (6*b*G p x)
  refine ⟨hi.add hj,?_⟩
  have htest := h.test_inequality hu hδ hδ'
  unfold extremal at htest
  have hh := mul_le_mul_of_nonneg_left (bill_control (n := n) hs hσ hσ' hR hp hrel)
    (show 0 ≤ 6*b*G p x from mul_nonneg (by positivity) (G_pos _ _).le)
  have hp' : 0 < p := by linarith
  have hr : R^2 ≤ R^(2-σ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hR hR' (by linarith)
  have h1 : 1 ≤ 2*G p x*p*R^(2-σ) := by
    have h2 := (h.bounds hu.nonneg).1
    have h3 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*G p x*p by positivity)
    linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2*p*R^2 by positivity)]
  rw [show (∫ z, excess a b σ p R u x y c δ z) =
       (∫ z, integrand a b σ (test p u x y c δ) x z) + (∫ z : X, 6*b*G p x * bill σ p R z)
       from integral_add hi hj,integral_const_mul,budget]
  linarith

theorem Contact.good_scale (h : Contact p u y c x)
    (hu : Supersolution a b σ 1 12 u) (ha : 0 < a) (hab : a ≤ b)
    (hs : 0 < s) (hσ : s ≤ σ) (hσ' : σ < 2) (hp : 1 ≤ p)
    (hR : 0 < R) (hR' : R ≤ 1) (hrel : 2*p*R^2 = 1) :
    ∃ r ∈ Ioc 0 R, ∃ δ ∈ Ioc 0 (r/16), Integrable (excess a b σ p R u x y c δ) ∧
    (∀ z, 0 ≤ excess a b σ p R u x y c δ z) ∧
    (∫ z in ringAt n r, excess a b σ p R u x y c δ z) ≤
      32*(budget n b s * G p x * p)*r^(2-σ) := by
  have hb := ha.trans_le hab
  have hL := mul_pos (mul_pos (budget_pos n hb hs) (G_pos p x)) (by linarith : 0 < p)
  obtain ⟨T,hT,hscl⟩ := good_ring n hR (sub_pos.mpr hσ') hL
  have hx : x ∈ ball (0:X) 12 := by simpa using h.loc
  obtain ⟨d,hd,hd'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  let δ := min d (min R (T/16))
  have hδ : 0 < δ := lt_min hd (lt_min hR (by positivity))
  have hδ' := (closedBall_subset_closedBall (show δ ≤ d from min_le_left _ _)).trans hd'
  have hn := h.excess_nonneg (σ := σ) hu.nonneg ha hab hp hrel hδ
    (show δ ≤ R from (min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hi,hh⟩ := h.excess_bound hu hb hs hσ hσ' hδ hδ' hp hR hR' hrel
  obtain ⟨r,⟨hr,hr'⟩,ht⟩ := hscl _ hi hn hh
  have hdlt : δ ≤ T/16 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨r,⟨hT.trans_le hr,hr'⟩,δ,⟨hδ,by linarith⟩,hi,hn,ht⟩

#print axioms Contact.good_scale

end NonLocalLib.Application.F4.Weak
