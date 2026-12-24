module

public import NonLocalLib.Application.N19System
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The vertical step of a power-graded mesh introduces y^q with
q = 2 - 2/γ. The mixed derivative has a finite q moment for any
positive q. We use only the spectral gap and the stated data norm. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ℕ ℝ H}

open NonLocalLib.Kernel.Extension Real

variable {s k q t : ℝ} {e : ℕ → ℝ} {U : ℝ → H} {f : H}

def cross (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s q : ℝ) (U : ℝ → H)
    (n : ℕ) (t : ℝ) :=
  t^(1-2*s+q) * e n * ⟪b n,deriv U t⟫^2

def crossFactor (s : ℝ) :=
  constant s ^ 2 * (4^s / Gamma (1-s)) * 2^(1-s)

lemma left_decay (hs : s ∈ Ioo (0:ℝ) 1) {m : ℝ} (hm : 0 < m) (ht : 0 < t) :
    m^s * mode (1-s) m t ≤ (4^s/Gamma (1-s)) * t^(-2*s) := by
  have h := mode_decay (complement hs) hm ht
  have e : m^s * m^(1-s) = m := by
    rw [← Real.rpow_add hm,show s+(1-s)=1 by ring,Real.rpow_one]
  rw [show 1-(1-s)=s by ring,show 2*(1-s)-2= -2*s by ring] at h
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hm (1-s))
  rw [mul_right_comm (m^s),e,mul_right_comm (4^s / Gamma (1-s))]
  exact h

lemma cross_estimate (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : Resolves b e s f U) (gap : ∀ n, k^2 ≤ e n) (ht : 0 < t) (q : ℝ) (n : ℕ) :
    ‖cross b e s q U n t‖ ≤
      crossFactor s * ((e n)^(1-s) * ⟪b n,f⟫^2) * decay q (k/2) t := by
  have hm := he n
  have j := Real.rpow_pos_of_pos hm s
  have v := mode_range (complement hs).1 hm t
  have m₂ := (fast (complement hs).1 (gap n) t).trans (mul_le_of_le_one_right
    (by positivity) (mode_range (complement hs).1 hm _).2)
  have p := mul_le_mul (left_decay hs hm ht) m₂ v.1 (by
    have := Gamma_pos_of_pos (complement hs).1
    positivity)
  let B := t^(1-2*s+q) * (t^(2*s-1))^2 * (constant s)^2 *
    ((e n)^(1-s) * ⟪b n,f⟫^2)
  have h := mul_le_mul_of_nonneg_left p (show 0 ≤ B by unfold B; positivity)
  have a : t^(1-2*s+q) * (t^(2*s-1))^2 * t^(-2*s) = t^(q-1) := by
    rw [← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht,← Real.rpow_add ht]
    norm_num
    congr 1
    ring
  rw [cross,Real.norm_of_nonneg (by positivity),(first hs he hu ht).2,
    first_formula hs hm ht,boundary]
  apply le_trans _ (h.trans_eq ?_)
  · unfold B
    rw [Real.rpow_sub hm 1 s,Real.rpow_one]
    apply le_of_eq
    field_simp
  · unfold B crossFactor decay
    rw [← a,show -(k/2)*t = -k*t/2 by ring]
    ring

end NonLocalLib.Application.N19.Spectral
