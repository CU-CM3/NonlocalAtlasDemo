module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierMargin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · uniform negativity of the normalized free sum
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}



variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

structure Local (L : ι → Vec d) (i : ι) (γ f : Vec d → ℝ) (R p α b F D : ℝ) : Prop where
  radius : 0 < R
  scale : 0 < p
  exponent : 0 ≤ α
  isolated : ∀ y ∈ ball (L i) R ∩ range L, y = L i
  weight : ∀ y ∈ ball (L i) R \ range L, γ y = 1 + (p / dist y (L i))^α
  pos : 0 < b
  lower : ∀ x ∈ ball (L i) R, f x ∈ Icc b F
  osc : 0 ≤ D
  lip : ∀ x ∈ ball (L i) R, ∀ y ∈ ball (L i) R, |f y-f x| ≤ D*dist y x

variable (H : Local L i γ f R p α b F D) (hf : Measurable f)
include H hf in
theorem patch (hh : h ≤ R/8) : Debias.Patch f (ball (L i) (R/2)) b h := by
  refine ⟨hf,measurableSet_ball,H.pos,?_⟩
  intro x hx y hy
  apply (H.lower y _).1
  rw [mem_ball] at hx ⊢
  linarith only [dist_triangle y x (L i),hy,hx,hh,H.radius]

include H in
theorem negative (hη : Radial η B) (j : Fin d) (hj : 0 < moment η j)
    (hβ : 0 < β) (he : β < α+2-d) (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/16 ∧ δ ≤ R/4 ∧ δ ≤ p ∧
    ∀ h : ℝ, ∀ hh : 0 < h, ∀ P : Debias.Patch f (ball (L i) (R/2)) b h,
    ∀ n : ℕ, ∀ z : Fin n → Vec d, ∀ k, ∀ r : ℝ, dist (z k) (L i) = r → 0 < r →
      r ≤ δ → h/r ≤ δ → Debias.Unbiased (Debias.chart P hh hη j) z k K 1 →
      Debias.graph z η h (weighted (L i) p r α) (power (L i) r β) (z k) < 0 := by
  obtain ⟨A,hA⟩ := budget (-α)
  obtain ⟨C,hC⟩ := budget β
  obtain ⟨t,ht,ht',hts⟩ := absorption H.exponent hβ he H.pos j hj p K A F (2*D) C
  let δ := min t (min (R/4) p)
  have hδ : δ ≤ t := min_le_left _ _
  have hd : δ ≤ R/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hp : δ ≤ p := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,lt_min ht (lt_min (by linarith [H.radius]) H.scale),hδ.trans ht',hd,hp,?_⟩
  intro h hh P n z k r hx hr hr' hs hu
  have ht₁ := hs.trans (hδ.trans ht')
  have hx' : z k ∈ ball (L i) (R/2) := mem_ball.mpr (by linarith)
  have hx₀ : z k ∈ ball (L i) R := mem_ball.mpr (by linarith)
  have hc := H.lower _ hx₀
  have hl (y : Vec d) (hy : dist y (z k) < 2*h) : |f y-f (z k)| ≤ 2*D*h := by
    have hy' : y ∈ ball (L i) R := mem_ball.mpr (by
      linarith only [dist_triangle y (z k) (L i),hy,hx,hr,hr',hd,(div_le_iff₀ hr).mp ht₁])
    exact (H.lip _ hx₀ y hy').trans (by linarith [mul_le_mul_of_nonneg_left hy.le H.osc])
  have hv := Debias.consistency P hh hη j hx' hu
    (multiplier hA H.exponent hx hr (hr'.trans hp) hh ht₁)
    (density H.pos.le hc (by linarith [H.osc]) hl) (controlled hC hx hr hh ht₁)
  have hv' := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 (sq_nonneg r)
  rw [balance _ _ _ _ _ _ hr,mul_sub,mul_left_comm (r^2) (moment η j),main_term hx hr] at hv'
  obtain ⟨hm,he'⟩ := hts r _ hr (hr'.trans hδ) (div_pos hh hr) (hs.trans hδ)
  have hbound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc.1 hβ.le) hm.le) hj.le
  apply neg_of_mul_neg_right _ (sq_nonneg r)
  linarith only [hv',he',hbound]

end NonLocalLib.Application.G8.PowerBarrier
