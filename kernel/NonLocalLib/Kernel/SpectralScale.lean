module

public import NonLocalLib.Kernel.SpectralMode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Transfer of levels and modes under positive rescaling -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}
variable {F : ℕ → Form H Y} {G : Form H Z} {r : ℕ → ℝ}

variable {U V : Form H Y}

/-- Preserve the test and lower subspaces when changing energy units. -/
def Level.scale (B : Level U k b) (ha : 0 ≤ a)
    (hl : ∀ y, V.lift y = U.lift y)
    (he : ∀ y, V.cost y = ENNReal.ofReal a * U.cost y) : Level V k (a*b) where
  nonneg := mul_nonneg ha B.nonneg
  low := B.low
  test := B.test
  finLow := B.finLow
  finTest := B.finTest
  dimLow := B.dimLow
  dimTest := B.dimTest
  below := by
    intro y
    obtain ⟨z,hz,hc⟩ := B.below y
    refine ⟨z,hz,?_⟩
    rw [he,hl,mul_assoc,ENNReal.ofReal_mul ha]
    exact mul_le_mul_of_nonneg_left hc bot_le
  trial := by
    intro z hz
    obtain ⟨y,hy,hc⟩ := B.trial z hz
    refine ⟨y,(hl y).trans hy,?_⟩
    rw [he,mul_assoc,ENNReal.ofReal_mul ha]
    exact mul_le_mul_of_nonneg_left hc bot_le

theorem Mode.unscale {u : Y} (M : Mode V (a*b) u) (ha : 0 < a)
    (hl : ∀ y, V.lift y = U.lift y) (he : ∀ y, V.cost y = ENNReal.ofReal a * U.cost y) :
    Mode U b u := by
  have h₁ := (ENNReal.ofReal_pos.mpr ha).ne'
  have h₂ := ENNReal.ofReal_ne_top (r := a)
  refine ⟨by rw [← hl]; exact M.unit,?_,?_⟩
  · have hc := M.value
    rw [he,ENNReal.ofReal_mul ha.le] at hc
    exact (ENNReal.mul_right_inj h₁ h₂).mp hc
  · intro y
    have hc := M.component y
    rw [he,hl,hl,mul_assoc,ENNReal.ofReal_mul ha.le] at hc
    exact (ENNReal.mul_le_mul_iff_right h₁ h₂).mp hc

#print axioms Level.scale
#print axioms Mode.unscale
end NonLocalLib.Kernel.VariationalSpectrum
