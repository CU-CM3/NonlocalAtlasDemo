module

public import NonLocalLib.Application.N16JacobiMajorant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One integrable majorant for all parameters in a bounded rectangle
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

def Dominates (s p a b B : ℝ) (F : ℝ → ℝ) :=
  IntegrableOn F (Ioi 0) ∧
    ∀ t ∈ Icc a b, ∀ w : ℝ, |w| ≤ B → ∀ r : ℝ, 0 < r → ‖both s p t w r‖ ≤ F r

theorem dominating (hc : Control s p U V C L) (hs : 0 < s) (hl : s < 1) (hp : 0 < p)
    (ha : U+δ ≤ a) (hb : b ≤ V-δ) (hd : 0 < δ) (he : δ ≤ 1) (hB : 0 ≤ B) :
    ∃ F, Dominates s p a b B F := by
  let ρ := min 1 (δ/(2*B+1))
  have hρ : 0 < ρ := by unfold ρ;positivity
  let K := 2*coeff s p C L (2*B+1)
  let H := 2*(max V 0+B^2)^p
  let F := fun r : ℝ => if r ≤ ρ then K*r^(-s) else H*r^(-(1+2*s))
  refine ⟨F,?_,?_⟩
  · have h₁ : IntegrableOn (fun r : ℝ => r^(-s)) (Ioc 0 ρ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have h₂ := integrableOn_Ioi_rpow_of_lt (a:=-(1+2*s)) (by linarith) hρ
    rw [← Ioc_union_Ioi_eq_Ioi hρ.le]
    exact IntegrableOn.union
      (IntegrableOn.congr_fun (h₁.const_mul K) (fun r hr => by simp [F,hr.2]) measurableSet_Ioc)
      (IntegrableOn.congr_fun (h₂.const_mul H)
        (fun r hr => by simp [F,not_le.mpr (mem_Ioi.mp hr)]) measurableSet_Ioi)
  intro t ht w hw r hr
  unfold F
  split_ifs with h
  · have hh : t ∈ Icc (U+δ) (V-δ) := ⟨ha.trans ht.1,ht.2.trans hb⟩
    have h₁ := h.trans (min_le_left _ _)
    have h₂ := (le_div_iff₀ (by positivity : 0 < 2*B+1)).mp (h.trans (min_le_right _ _))
    rw [mul_comm] at h₂
    exact both_short hc hs hl hp hh he hw hr h₁ h₂
  exact both_far hp (ht.2.trans (by linarith : b ≤ V)) hw hr

theorem Dominates.int (hf : Dominates s p a d B F) (hp : 0 < p)
    (ht : t ∈ Icc a d) (hb : |b| ≤ B) : IntegrableOn (both s p t b) (Ioi 0) :=
  hf.1.mono' ((both_cont hp _ _ _).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hr => hf.2 t ht b hb _ hr)

end NonLocalLib.Application.N16.Jacobi
