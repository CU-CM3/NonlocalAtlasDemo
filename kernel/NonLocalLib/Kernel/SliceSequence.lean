module

public import NonLocalLib.Kernel.SliceRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Vanishing losses with a uniform jump count and L² control -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

theorem Data.family (T : Data D f M A B s z u) (H : Potential f a b) :
    ∃ (e : ℕ → ℝ) (V : ∀ n, Packet D f u M A B (lowerLimit D f s z) a b (e n)),
      Tendsto e atTop (𝓝 0) ∧ (∀ n, e n ≤ a) ∧
      (∀ n, ‖(V n).W.P.vector (V n).g‖^2 ≤ 2*(lowerLimit D f s z+1)/a) ∧
      (∀ n, ((V n).J.card:ℝ) ≤ 2*(lowerLimit D f s z+1)/b) := by
  let c := min 1 (min (a/2) (b/2))
  have ha := H.pos
  have hb := H.cap
  have hc : 0 < c := by unfold c; positivity
  let e := fun n : ℕ => c * (1/((n:ℝ)+1))
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have ht : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
  have h₁ (n : ℕ) : e n ≤ c :=
    mul_le_of_le_one_right hc.le (div_le_one_of_le₀ (by simp) (by positivity))
  have h₂ (n : ℕ) := (le_min_iff.mp (h₁ n)).1
  have h₃ (n : ℕ) := le_min_iff.mp (le_min_iff.mp (h₁ n)).2
  have h₄ (n : ℕ) := (h₃ n).1.trans_lt (half_lt_self ha)
  let V := fun n => Classical.choice (T.packet H (he n) (h₄ n))
  have h₅ (n : ℕ) := (V n).norm_bound (h₂ n) (h₃ n).1 (h₃ n).2 ha hb
  exact ⟨e,V,ht,fun n => (h₄ n).le,fun n => (h₅ n).1,fun n => (h₅ n).2⟩

#print axioms Data.family
end NonLocalLib.Kernel.SliceLimit
