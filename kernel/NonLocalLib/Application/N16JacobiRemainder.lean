module

public import NonLocalLib.Application.N16JacobiTaylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform second differences for short radial increments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}
variable {A B M C H L : ℝ} {F D : ℝ → ℝ}
variable {U V D₀ ρ : ℝ}

theorem displacement (hB : |b| ≤ B) (hr : 0 < r) (he : r ≤ 1) :
    |height t b r - t| ≤ (2*B+1)*r := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hB
  unfold height
  rw [abs_le]
  constructor <;> nlinarith

def coeff (s p C L D₀ : ℝ) := p*C*D₀^s*D₀ + p*L

theorem coeff_nn (hc : Control s p U V C L) (hp : 0 < p) (hD : 0 ≤ D₀) :
    0 ≤ coeff s p C L D₀ := by
  have ha := hc.nonneg
  have hb := hc.pos
  unfold coeff
  positivity

theorem Control.short (hc : Control s p U V C L) (hs : 0 < s) (hl : s < 1)
    (hp : 0 < p) (ht : t ∈ Icc (U+δ) (V-δ)) (hd : δ ≤ 1)
    (hB : |b| ≤ B) (hr : 0 < r) (he : r ≤ 1) (he' : (2*B+1)*r ≤ δ) :
    |posPow p (height t b r) - posPow p t - p*posPow (p-1) t*(2*b*r)| ≤
      coeff s p C L (2*B+1)*r^s*r := by
  have hB' := (abs_nonneg _).trans hB
  have hD : 0 ≤ 2*B+1 := by positivity
  have hs' := hc.nonneg
  have hL := hc.pos
  have hm := displacement (t:=t) hB hr he
  have ht' : t ∈ Icc U V := by
    have h' := (abs_nonneg _).trans (hm.trans he')
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hy : height t b r ∈ Icc U V := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hm.trans he')
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h := hc.taylor hs hp ht' hy ((hm.trans he').trans hd)
  have h₁ : p*C*|height t b r-t|^s*|height t b r-t| ≤
      p*C*(2*B+1)^s*(2*B+1)*r^s*r := by
    calc
      _ ≤ p*C*((2*B+1)*r)^s*((2*B+1)*r) := by gcongr
      _ = _ := by rw [Real.mul_rpow hD hr.le];ring
  have h₂ : |p*posPow (p-1) t*r^2| ≤ p*L*r^s*r := by
    rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_nonneg (sq_nonneg r),sq,← mul_assoc]
    have hh := hc.size _ ht'
    have hh' := sublinear_lower hs hl hr.le he
    gcongr
  rw [coeff,abs_le]
  obtain ⟨ha,hb⟩ := abs_le.mp (h.trans h₁)
  obtain ⟨he₁,he₂⟩ := abs_le.mp h₂
  unfold height at *
  constructor <;> linarith

end NonLocalLib.Application.N16.Jacobi
