module

public import NonLocalLib.Kernel.SliceChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Diagonal choice of grid size and common shift for arbitrary L² input -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

theorem Data.chain (T : Data D f M A B s z u) (H : Potential f a b)
    (he : 0 < ε) {R : ℝ} (hr : 0 < R) :
    ∃ W : Chain D f u M A B (lowerLimit D f s z) ε, W.P.h ≤ R := by
  let L := lowerLimit D f s z
  have hl : 0 ≤ L := T.lower_nonneg H
  let c := (L+ε)/ε
  have hc : 0 < c := by unfold c; positivity
  let δ := ε/(1+2*c)
  have hp : 0 < 1+2*c := by positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hi : (1+2*c)*δ = ε := mul_div_cancel₀ _ hp.ne'
  have hδε : δ ≤ ε := by nlinarith [mul_pos hc hδ]
  have hu : IntegrableOn (D.indicator u) (Ioc A (B+1)) := T.integrable.integrableOn
  obtain ⟨g,hg,hg'⟩ := Integrable.exists_boundedContinuous_integral_sub_le hu hδ
  have hg₁ : diff A (B+1) (D.indicator u) g ≤ δ := hg
  obtain ⟨r,h₁,h₂⟩ := oscillate g.continuous A B he
  obtain ⟨n,hn,hk,hv⟩ := T.pick hδ (show 0 < min (min r ε) (min 1 R) by positivity)
  obtain ⟨⟨hnr,hne⟩,hn1,hnR⟩ := (show (s n < r ∧ s n < ε) ∧ s n < 1 ∧ s n < R by
    simpa only [lt_min_iff] using hn)
  let P := mesh T.room (T.step n) hn1.le
  have h₃ : diff A (B+1) (bounded D M (z n)) g ≤ δ+δ :=
    (diff_triangle (int_bounded T.domain.measurableSet (T.meas n) _ _ _) hu hg').trans
      (add_le_add hk.le hg₁)
  have h₄ : action D f P.h (z n) + c * diff A (B+1) (bounded D M (z n)) g < L+ε := by
    change action D f (s n) (z n) + _ < lowerLimit D f s z + ε
    linarith only [hv,mul_le_mul_of_nonneg_left h₃ hc.le,hi]
  obtain ⟨W,hW⟩ := chain_from_offset P T.domain.measurableSet T.nonneg H T.integrable
    g.continuous (hg₁.trans hδε) he hne.le (h₂ _ hnr) hc (div_mul_cancel₀ _ he.ne').symm.le
    (T.meas n) T.inside h₄
  exact ⟨W,hW.trans_le hnR.le⟩

#print axioms Data.chain
end NonLocalLib.Kernel.SliceLimit
