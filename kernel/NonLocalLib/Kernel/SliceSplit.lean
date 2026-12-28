module

public import NonLocalLib.Kernel.SliceChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Payment for the slopes, large increments and residual -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}

variable (P : Grid A B) (d : ℕ → ℝ) (L : Cut f a b ε)

def Grid.grad (i : ℕ) := if (d i)^2/P.h ≤ L.low then d i/P.h else 0

def Grid.largeSet := (Finset.range P.N).filter fun i => L.high ≤ (d i)^2/P.h

def Grid.residual (g : ℕ → ℝ) (J : Finset ℕ) (i : ℕ) :=
  d i - P.h*g i - if i ∈ J then d i else 0

theorem Grid.local_bound (H : Potential f a b) (he : 0 < ε)
    (hs : P.h ≤ (ε*f L.low)^2/L.high) {i : ℕ} (hi : i ∈ Finset.range P.N) :
    (a-ε) * (P.h * (P.grad d L i)^2) + (if i ∈ P.largeSet d L then b-ε else 0)
      ≤ f ((d i)^2/P.h) ∧
    |P.residual d (P.grad d L) (P.largeSet d L) i| ≤ ε * f ((d i)^2/P.h) := by
  have hp := P.pos
  have h₀ : 0 ≤ (d i)^2/P.h := by positivity
  have hf := H.nonneg h₀
  have hmem : i ∈ P.largeSet d L ↔ L.high ≤ (d i)^2/P.h := by simp [Grid.largeSet,hi]
  by_cases hl : (d i)^2/P.h ≤ L.low
  · have hx := mt hmem.mp (not_le_of_gt (hl.trans_lt L.lt))
    have hy : P.h * (d i/P.h)^2 = (d i)^2/P.h := by field_simp
    simp only [Grid.residual,Grid.grad,hl,ite_true,hx,ite_false,hy,add_zero,
      mul_div_cancel₀ _ hp.ne',sub_self,abs_zero]
    exact ⟨L.small _ h₀ hl,mul_nonneg he.le hf⟩
  · by_cases hh : i ∈ P.largeSet d L
    · simp only [Grid.residual,Grid.grad,hl,ite_false,hh,ite_true,zero_pow (by decide : 2 ≠ 0),
        mul_zero,zero_add,sub_zero,sub_self,abs_zero]
      exact ⟨L.large _ (hmem.mp hh),mul_nonneg he.le hf⟩
    · simp only [Grid.residual,Grid.grad,hl,ite_false,hh,zero_pow (by decide : 2 ≠ 0),
        mul_zero,zero_add,sub_zero]
      exact ⟨hf,L.middle H he hp hs (le_of_not_ge hl) (le_of_not_ge (mt hmem.mpr hh))⟩

abbrev ScalarField := Lp ℝ 2 (volume : Measure ℝ)

def Grid.vector (g : ℕ → ℝ) : ScalarField := (P.mem g).toLp (P.piece g)

theorem Grid.vector_norm (g : ℕ → ℝ) :
    ‖P.vector g‖^2 = ∑ i ∈ Finset.range P.N, P.h*(g i)^2 := by
  rw [← P.square,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(P.mem g).coeFn_toLp] with x hx
  rw [Real.inner_apply,sq]
  exact congrArg₂ (· * ·) hx hx

#print axioms Grid.local_bound
#print axioms Grid.vector_norm
end NonLocalLib.Kernel.SliceLimit
