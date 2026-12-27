module

public import NonLocalLib.Application.C9DirichletChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation in frequency space for arbitrary L² fields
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


def shift (z : X) : Spectrum n →L[ℝ] Spectrum n :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume z)).toContinuousLinearMap

def twist (z ξ : X) : ℂ := fourierChar ⟪z,ξ⟫

theorem shift_ae (z : X) (U : Spectrum n) : ∀ᵐ x ∂volume, shift z U x = U (x+z) :=
  Lp.coeFn_compMeasurePreserving U (measurePreserving_add_right volume z)

theorem twist_bounded (z : X) : L2Multiplier.Bound 1 (twist z) where
  nonneg := zero_le_one
  measurable := (continuous_subtypeVal.comp
    (continuous_fourierChar.comp (continuous_const.inner continuous_id))).measurable
  le _ := (Circle.norm_coe _).le

theorem shift_test (z : X) (f : 𝓢(X,ℂ)) :
    wave n (shift z (f.toLp 2)) = L2Multiplier.op volume 1 (twist z) (wave n (f.toLp 2)) := by
  let g := SchwartzMap.compSubConstCLM ℂ (-z) f
  have hg : (g : X → ℂ) = f ∘ (fun x => x+z) := by
    ext x
    simp [g]
  have ha : ∀ᵐ x ∂volume, f.toLp 2 volume x = f x :=
    f.coeFn_toLp (p := 2) (by norm_num) volume
  have he : shift z (f.toLp 2) = g.toLp 2 := by
    apply Lp.ext
    filter_upwards [shift_ae z (f.toLp 2),(measurePreserving_add_right volume z).quasiMeasurePreserving.ae ha,
      g.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0)] with x hx hf he
    rw [hx,hf,he,hg]
    rfl
  rw [he]
  change 𝓕 (g.toLp 2) = L2Multiplier.op _ _ _ (𝓕 (f.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 g).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0),
    (𝓕 f).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0),
    (twist_bounded z).apply_ae ((𝓕 f).toLp 2)] with ξ h1 h2 h3
  rw [h1,h3,h2,SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,hg]
  exact E6Continue.Spectral.wave_shift f z ξ

theorem shift_wave (z : X) (U : Spectrum n) :
    ∀ᵐ ξ ∂volume, wave n (shift z U) ξ = twist z ξ * wave n U ξ := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := X) (F := ℂ) (μ := volume)
    (by norm_num : (2:ℝ≥0∞) ≠ ∞)
  have h := hd.induction_on (p := fun f => wave n (shift z f) =
      L2Multiplier.op volume 1 (twist z) (wave n f))
    U (isClosed_eq (by fun_prop) (by fun_prop)) (shift_test z)
  rw [h]
  exact (twist_bounded z).apply_ae _

end NonLocalLib.Application.C9.Dirichlet
