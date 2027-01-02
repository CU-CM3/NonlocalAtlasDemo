module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-!
# Dual bounds from signed work quotients

Only directions of positive energy enter the quotient. Adjoining zero
handles the zero space. On a symmetric space, a bound on signed work
is automatically a bound on absolute work.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.DualWork

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Submodule ℝ E} {N F : E → ℝ} {m : ℝ}

def ratios (W : Submodule ℝ E) (N F : E → ℝ) :=
  insert 0 {r | ∃ v ∈ W, 0 < N v ∧ r = F v / N v}

def dual (W : Submodule ℝ E) (N F : E → ℝ) := sSup (ratios W N F)

theorem zero_mem (W : Submodule ℝ E) (N F : E → ℝ) : 0 ∈ ratios W N F :=
  Set.mem_insert _ _

theorem nonneg (h : BddAbove (ratios W N F)) : 0 ≤ dual W N F :=
  le_csSup h (zero_mem _ _ _)

theorem upper (hm : 0 ≤ m) (h : ∀ v ∈ W, |F v| ≤ m * N v) :
    m ∈ upperBounds (ratios W N F) := by
  rintro _ (rfl | ⟨v,hv,hp,rfl⟩)
  · exact hm
  exact (div_le_iff₀ hp).mpr ((le_abs_self _).trans (h v hv))

theorem least (hm : 0 ≤ m) (h : ∀ v ∈ W, |F v| ≤ m * N v) : dual W N F ≤ m :=
  csSup_le ⟨_,zero_mem _ _ _⟩ (upper hm h)

theorem controls (h : BddAbove (ratios W N F))
    (even : ∀ v, N (-v) = N v) (odd : ∀ v, F (-v) = -F v)
    (coercive : ∃ c > 0, ∀ v ∈ W, c * ‖v‖ ≤ N v) (v : E) (hv : v ∈ W) :
    |F v| ≤ dual W N F * N v := by
  obtain ⟨c,hc,low⟩ := coercive
  have bound (y : E) (hy : y ∈ W) : F y ≤ dual W N F * N y := by
    by_cases hz : y = 0
    · subst y
      have hf := odd 0
      rw [neg_zero] at hf
      have hn : 0 ≤ N 0 := by simpa using low 0 hy
      linarith only [hf,mul_nonneg (nonneg h) hn]
    have pos := (mul_pos hc (norm_pos_iff.mpr hz)).trans_le (low _ hy)
    exact (div_le_iff₀ pos).mp (le_csSup h (Set.mem_insert_of_mem _ ⟨y,hy,pos,rfl⟩))
  have neg := bound (-v) (W.neg_mem hv)
  rw [even,odd] at neg
  exact abs_le.mpr ⟨neg_le.mp neg,bound _ hv⟩

/-- A nonzero maximizing field yields equality in the dual estimate. -/
theorem sharp (hm : 0 ≤ m) (h : ∀ v ∈ W, |F v| ≤ m * N v)
    {u : E} (hu : u ∈ W) (hn : N u = m) (he : F u = m ^ 2) :
    dual W N F = m := by
  refine le_antisymm (least hm h) ?_
  have hb : BddAbove (ratios W N F) := ⟨_,upper hm h⟩
  rcases hm.eq_or_lt with h₀ | hp
  · exact h₀ ▸ nonneg hb
  refine le_csSup hb (Set.mem_insert_of_mem _ ⟨u,hu,by rwa [hn],?_⟩)
  rw [he,hn,sq,mul_div_cancel_right₀ _ hp.ne']

#print axioms controls
#print axioms sharp

end NonLocalLib.Kernel.DualWork
