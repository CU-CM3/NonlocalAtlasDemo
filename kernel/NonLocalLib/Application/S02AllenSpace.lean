module

public import NonLocalLib.Application.S02Comparison
public import NonLocalLib.Application.S02
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S02 · Dissipation, exact cubic projection and multiplier residual

Use the real Hilbert structure on periodic complex L². Physical
solutions are real-valued trigonometric polynomials, with both signs
of the frequency and with the constant mode included.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open NonLocalLib.Kernel.Symbol

namespace NonLocalLib.Application.S02.Allen

attribute [local instance] period_pos

local notation "μ" => (AddCircle.haarAddCircle (T := 2 * π))
abbrev Coeff := ℤ → ℂ

def diag (s : Finset ℤ) (m : ℤ → ℝ) (a : Coeff) :=
  NonLocalLib.Kernel.Spectral.apply s wave a m

def symbol (ρ : ℝ → ℝ) (δ : ℝ) (n : ℤ) := eigen ρ δ n
def lap (n : ℤ) : ℝ := (n:ℝ)^2
def biharmonic (n : ℤ) : ℝ := (n:ℝ)^4

def cubic (s : Finset ℤ) (a b : Coeff) : ℝ :=
  ∫ x, (polynomial s a x).re ^ 3 * (polynomial s b x).re ∂μ

variable (s : Finset ℤ) (a b : Coeff)

theorem load_sub : load s (a-b) = load s a - load s b := by
  simp only [load, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem diag_sub (m : ℤ → ℝ) : diag s m (a-b) = diag s m a - diag s m b := by
  simp only [diag, NonLocalLib.Kernel.Spectral.apply, Pi.sub_apply, mul_sub,
    sub_smul, Finset.sum_sub_distrib]

theorem dissipative (m : ℤ → ℝ) (hm : ∀ n, 0 ≤ m n) :
    0 ≤ ⟪diag s m a,load s a⟫ := by
  have h : ‖diag s m a‖^2 + ‖load s a‖^2 ≤ ‖diag s m a + load s a‖^2 := by
    unfold load diag NonLocalLib.Kernel.Spectral.apply
    rw [← Finset.sum_add_distrib]
    have eq (n : ℤ) : ((m n : ℂ) * a n) • wave n + a n • wave n =
        (((m n + 1 : ℝ) : ℂ) * a n) • wave n := by
      rw [Complex.ofReal_add, add_mul, Complex.ofReal_one, one_mul, add_smul]
    simp_rw [eq]
    rw [NonLocalLib.Kernel.Spectral.norm_sq orthogonal, NonLocalLib.Kernel.Spectral.norm_sq orthogonal,
      NonLocalLib.Kernel.Spectral.norm_sq orthogonal, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm n),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hm n])]
    nlinarith [mul_nonneg (hm n) (sq_nonneg ‖a n‖)]
  rw [norm_add_sq_real] at h
  linarith

theorem poly_cont : Continuous (polynomial s a) := by
  exact continuous_finsetSum s fun n _ => continuous_const.mul (AddCircle.fourier n).continuous

theorem cube_int :
    Integrable (fun x => (polynomial s a x).re ^ 3 * (polynomial s b x).re) μ :=
  (((poly_cont s a).re.pow 3).mul (poly_cont s b).re).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem monotone_cube : 0 ≤ cubic s a (a-b) - cubic s b (a-b) := by
  unfold cubic
  rw [← integral_sub (cube_int ..) (cube_int ..)]
  apply integral_nonneg
  intro x
  have h : polynomial s (a-b) x = polynomial s a x - polynomial s b x := by
    simp only [polynomial, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp only [Pi.zero_apply, h, Complex.sub_re, ← sub_mul]
  generalize (polynomial s a x).re = u
  generalize (polynomial s b x).re = v
  have t : 0 ≤ u^2 + u*v + v^2 := by nlinarith [sq_nonneg (u+v),sq_nonneg (u-v)]
  convert mul_nonneg (sq_nonneg (u-v)) t using 1
  ring

variable {ρ : ℝ → ℝ} {δ : ℝ}

theorem symbol_pos (h : Normalized ρ) (hm : AntitoneOn ρ (Ioc (0:ℝ) 1)) (hd : 0 < δ)
    (n : ℤ) : 0 ≤ symbol ρ δ n := by
  by_cases hn : n = 0
  · simp [hn,symbol,eigen,half,mode,gap]
  exact (h.eigen_pos hm hd (Int.cast_ne_zero.mpr hn)).le

/-- The zero frequency is retained. It contributes zero to both
diffusion operators and their difference. -/
theorem residual (h : Normalized ρ) (hd : 0 < δ) :
    ‖diag s lap a - diag s (symbol ρ δ) a‖ ≤ δ ^ 2 / 12 * ‖diag s biharmonic a‖ := by
  let f := fun n => (biharmonic n : ℂ) * a n
  let g := fun n => (lap n - symbol ρ δ n) / biharmonic n
  have eq : diag s lap a - diag s (symbol ρ δ) a = diag s g f := by
    unfold diag NonLocalLib.Kernel.Spectral.apply
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← sub_smul]
    by_cases hn : n = 0
    · simp [g,f,hn,lap,biharmonic,symbol,eigen,half,mode,gap]
    have ne : (biharmonic n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 (Int.cast_ne_zero.mpr hn))
    unfold g f
    rw [Complex.ofReal_div, Complex.ofReal_sub, ← sub_mul]
    congr 1
    field_simp
  rw [eq]
  apply NonLocalLib.Kernel.Spectral.multiplier orthogonal s f g (by positivity)
  intro n _
  by_cases hn : n = 0
  · simp [g,biharmonic,hn]; positivity
  exact h.smoothed_gap hd (Int.cast_ne_zero.mpr hn)

#print axioms residual
#print axioms monotone_cube

end NonLocalLib.Application.S02.Allen
