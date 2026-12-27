module

public import NonLocalLib.Application.C9DirichletTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conjugate reflection in L² and inverse transforms of Hermitian data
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


theorem reflect_integral (f : X → ℂ) (ξ : X) :
    𝓕 (fun x => conj (f x)) ξ = conj (𝓕 f (-ξ)) := by
  rw [Real.fourier_eq,Real.fourier_eq,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [inner_neg_right,neg_neg,Circle.smul_def,smul_eq_mul,map_mul,AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

theorem reflect_test (f : 𝓢(X,ℂ)) :
    wave n (cj n (f.toLp 2)) = cj n (flip n (wave n (f.toLp 2))) := by
  let g := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f
  have he : cj n (f.toLp 2) = g.toLp 2 := by
    apply Lp.ext
    filter_upwards [cj_ae (f.toLp 2),f.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0),
      g.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0)] with x hx hf hg
    rw [hx,hf,hg]
    rfl
  rw [he]
  change 𝓕 (g.toLp 2) = cj n (flip n (𝓕 (f.toLp 2)))
  rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  have ha : ∀ᵐ x ∂volume, (𝓕 f).toLp 2 volume x = (𝓕 f) x :=
    (𝓕 f).coeFn_toLp (p := 2) (by norm_num) volume
  apply Lp.ext
  filter_upwards [(𝓕 g).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0),
    cj_ae (flip n ((𝓕 f).toLp 2)),flip_ae ((𝓕 f).toLp 2),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae ha] with x hg h1 h2 hf
  rw [hg,h1,h2,hf,SchwartzMap.fourier_coe,SchwartzMap.fourier_coe]
  exact reflect_integral f x

theorem reflect (u : Spectrum n) : wave n (cj n u) = cj n (flip n (wave n u)) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := X) (F := ℂ) (μ := volume)
    (by norm_num : (2:ℝ≥0∞) ≠ ∞)
  exact hd.induction_on (p := fun f => wave n (cj n f) = cj n (flip n (wave n f)))
    u (isClosed_eq (by fun_prop) (by fun_prop)) reflect_test

def Herm (u : Spectrum n) := ∀ᵐ ξ ∂volume, u ξ = conj (u (-ξ))

theorem real_iff (u : Spectrum n) : cj n u = u ↔ Herm (wave n u) := by
  have h1 := cj_ae (flip n (wave n u))
  have h2 := flip_ae (wave n u)
  constructor
  · intro h
    have he := reflect u
    rw [h] at he
    filter_upwards [h1,h2] with ξ hx hy
    rw [hy,← he] at hx
    exact hx
  intro h
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  change wave n _ = wave n _
  rw [reflect]
  apply Lp.ext
  filter_upwards [h1,h2,h] with ξ hx hy hz
  rw [hx,hy,← hz]

end NonLocalLib.Application.C9.Dirichlet
