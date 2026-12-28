module

public import NonLocalLib.Kernel.Gamma
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Rayleigh comparisons without selecting a convergent eigenbasis -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}

/-- An energy whose admissible functions have representatives in H.
The representation may forget values off the sampled support. -/
structure Form (H Y : Type*) where
  lift : Y → H
  cost : Y → ℝ≥0∞

/-- The first k levels are counted with multiplicity, starting at k=0.
The lower estimate permits removing a vector in their span. -/
structure Level (F : Form H Y) (k : ℕ) (a : ℝ) where
  nonneg : 0 ≤ a
  low : Submodule ℝ H
  test : Submodule ℝ H
  finLow : FiniteDimensional ℝ low
  finTest : FiniteDimensional ℝ test
  dimLow : finrank ℝ low = k
  dimTest : finrank ℝ test = k+1
  below : ∀ y, ∃ z ∈ low, ENNReal.ofReal (a * ‖F.lift y-z‖^2) ≤ F.cost y
  trial : ∀ z ∈ test, ∃ y, F.lift y = z ∧ F.cost y ≤ ENNReal.ofReal (a * ‖z‖^2)

variable {F : Form H Y} {G : Form H Z}

theorem Level.lower (A : Level F k a) (v : H) (hv : v ∈ A.lowᗮ) (hn : ‖v‖ = 1)
    (y : Y) : ENNReal.ofReal (a * ⟪F.lift y,v⟫^2) ≤ F.cost y := by
  obtain ⟨w,hw,he⟩ := A.below y
  have hz : ⟪w,v⟫ = 0 := hv w hw
  have hc := abs_real_inner_le_norm (F.lift y-w) v
  rw [inner_sub_left,hz,sub_zero,hn,mul_one] at hc
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ A.nonneg)) he
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2

theorem Level.witness (A : Level F k a) (B : Level G k b) :
    ∃ y : Y, ‖F.lift y‖ = 1 ∧ F.lift y ∈ A.test ∧ F.cost y ≤ ENNReal.ofReal a ∧
      F.lift y ∈ B.lowᗮ := by
  let _ := A.finTest
  let _ := B.finLow
  let P : A.test →ₗ[ℝ] B.low := B.low.orthogonalProjectionOnto.toLinearMap.comp A.test.subtype
  have hl : finrank ℝ B.low < finrank ℝ A.test := by rw [A.dimTest,B.dimLow]; omega
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := P) hl)
  have h₀ : (z:H) ≠ 0 := by simpa using hn
  have hu : (z:H) ∈ B.lowᗮ :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (LinearMap.mem_ker.mp hz)
  have hv : normalize (z:H) ∈ A.test := A.test.smul_mem _ z.property
  have hw : normalize (z:H) ∈ B.lowᗮ := B.lowᗮ.smul_mem _ hu
  obtain ⟨y,hy,he⟩ := A.trial _ hv
  have eq := norm_normalize h₀
  rw [eq,one_pow,mul_one] at he
  exact ⟨y,by rw [hy,eq],hy.symm ▸ hv,he,hy.symm ▸ hw⟩

#print axioms Level.lower
#print axioms Level.witness
end NonLocalLib.Kernel.VariationalSpectrum
