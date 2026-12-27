module

public import NonLocalLib.Application.C9DirichletOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 convolution and Plancherel range coincide for p = 2
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {Ω : Set (Space n)}

open C10.Average
variable {p : ℝ≥0∞}


/-- Convolution space in Definition 2.1. -/
def BesselRange (s : ℝ) (u : X → ℝ) (p : ℝ≥0∞) : Prop :=
  ∃ f : X → ℝ, MemLp f p volume ∧ u =ᵐ[volume] convolve s f

theorem convolve_wave (hs : 0 < s) (hf : Integrable f) (ξ : X) :
    𝓕 (toC (convolve s f)) ξ = bessel s ξ * 𝓕 (toC f) ξ := by
  have he : toC (convolve s f) = convolution (toC (g s)) (toC f) (ContinuousLinearMap.mul ℂ ℂ)
      volume := by
    funext x
    simp only [toC,convolve,convolution,ContinuousLinearMap.mul_apply',← integral_complex_ofReal,
      Complex.ofReal_mul]
  rw [he,Real.fourier_mul_convolution_eq (f₁:=toC (g s)) (f₂:=toC f) ((g_int n hs).ofReal (𝕜:=ℂ)) (hf.ofReal (𝕜:=ℂ)),
    g_symbol hs]

theorem Gop_eq (n : ℕ) (hs : 0 < s) :
    Gop n hs (by norm_num : (2:ℝ≥0∞) ≠ ⊤) = J n s := by
  apply ContinuousLinearMap.ext
  intro U
  refine (SchwartzMap.denseRange_toLpCLM (F:=ℝ) (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).induction_on
    U (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) ?_
  intro φ
  let V := φ.toLp 2 volume
  have hv := φ.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume
  have hφ : Integrable (convolve s φ) :=
    memLp_one_iff_integrable.mp (convolve_est hs le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr φ.integrable)).1
  have hz := Gop_ae hs (by norm_num) V
  rw [convolve_congr s hv] at hz
  change Gop n hs _ V = J n s V
  apply trans_inj
  apply Lp.ext
  filter_upwards [integral_trans hφ _ hz,integral_trans φ.integrable V hv,(bessel_symbol hs.le).apply V]
    with ξ hx hy ht
  rw [hx,convolve_wave hs φ.integrable,← hy]
  exact ht.symm

theorem range_iff (hs : 0 < s) (U : Field n) :
    BesselRange s U 2 ↔ Bessel s U := by
  rw [image hs.le]
  constructor
  · rintro ⟨f,hf,h⟩
    refine ⟨hf.toLp f, Lp.ext ?_⟩
    have he := Gop_ae hs (by norm_num) (hf.toLp f)
    rw [Gop_eq n hs,convolve_congr s hf.coeFn_toLp] at he
    exact he.trans h.symm
  rintro ⟨V,rfl⟩
  refine ⟨V,Lp.memLp V,?_⟩
  rw [← Gop_eq n hs]
  exact Gop_ae hs _ _

end NonLocalLib.Application.C9.Dirichlet
