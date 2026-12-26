module

public import NonLocalLib.Application.H9ContinueVolterraLaplace
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Fourier.Inversion
/-!
# H9 · Normalized gamma kernels and Fourier transform on a vertical line
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

def gammaWeight (p : ℝ) : ℝ → ℂ :=
  (Set.Ioi (0:ℝ)).indicator (fun s : ℝ => (↑(s^(p-1)):ℂ) / (Real.Gamma p:ℂ))

def damped (p : ℝ) (z : ℂ) (s : ℝ) :=
  exp (-(z*s)) * gammaWeight p s

theorem gamma_pos (p : ℝ) (hs : 0 < s) :
    gammaWeight p s = (↑(s^(p-1)):ℂ) / (Real.Gamma p:ℂ) :=
  indicator_of_mem (show s ∈ Set.Ioi 0 from hs) _

theorem gamma_causal (p : ℝ) (hs : s ≤ 0) : gammaWeight p s = 0 :=
  indicator_of_notMem (show s ∉ Set.Ioi 0 from not_lt.mpr hs) _

theorem gamma_cont_pos (p : ℝ) (hs : 0 < s) : ContinuousAt (gammaWeight p) s := by
  have he : gammaWeight p =ᶠ[𝓝 s] fun u : ℝ => (↑(u^(p-1)):ℂ) / (Real.Gamma p:ℂ) :=
    (lt_mem_nhds hs).mono (fun u hu => gamma_pos p hu)
  refine ContinuousAt.congr ?_ he.symm
  exact (continuous_ofReal.continuousAt.comp
    (continuousAt_id.rpow_const (.inl hs.ne'))).div_const _

theorem damped_raw (p : ℝ) (z : ℂ) :
    damped p z = (Set.Ioi (0:ℝ)).indicator (fun s => rawWeight p z s / (Real.Gamma p:ℂ)) := by
  funext s
  by_cases hs : 0 < s
  · rw [damped,gamma_pos p hs,indicator_of_mem (show s ∈ Set.Ioi 0 from hs),rawWeight,← mul_div_assoc,mul_comm]
  · rw [damped,gamma_causal p (le_of_not_gt hs),indicator_of_notMem (show s ∉ Set.Ioi 0 from hs),mul_zero]

theorem damped_integrable (hp : 0 < p) (hz : 0 < z.re) :
    Integrable (damped p z) := by
  rw [damped_raw]
  exact IntegrableOn.integrable_indicator ((raw_integrable hp hz).div_const _) measurableSet_Ioi

theorem gamma_laplace (hp : 0 < p) (hz : 0 < z.re) :
    (∫ s, damped p z s) = scalarMode p z := by
  rw [damped_raw,integral_indicator measurableSet_Ioi,integral_div,raw_laplace hp hz,
    mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hp).ne')]

theorem scalar_decay (h : Stable k α cfl β θ) (hp : 1 < p) :
    Decay (scalarMode p) θ p 1 := by
  refine ⟨h.angle,h.limit,hp,zero_lt_one,(power_diff (-p)).mono h.sector_slit,fun z _ => ?_⟩
  rw [scalarMode,norm_cpow_real,one_mul]

open scoped FourierTransform

theorem gamma_fourier (hp : 0 < p) (hd : 0 < δ) (x : ℝ) :
    𝓕 (damped p δ) x = scalarMode p (line δ (2*Real.pi*x)) := by
  rw [← gamma_laplace hp (show 0 < (line δ (2*Real.pi*x)).re by simpa [line] using hd),
    Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with s
  rw [damped,damped,smul_eq_mul,← mul_assoc,← exp_add]
  congr 2
  unfold line
  push_cast
  ring

theorem gamma_fourier_integrable (h : Stable k α cfl β θ) (hp : 1 < p) (hd : 0 < δ) :
    Integrable (𝓕 (damped p δ)) := by
  rw [show 𝓕 (damped p δ) = fun x : ℝ => scalarMode p (line δ (2*Real.pi*x)) from
    funext (gamma_fourier (zero_lt_one.trans hp) hd)]
  exact (integrable_comp_mul_left_iff (fun y => scalarMode p (line δ y))
    (show 2*Real.pi ≠ 0 by positivity)).mpr ((scalar_decay h hp).line_integrable hd)

#print axioms gamma_laplace
#print axioms gamma_fourier_integrable

end NonLocalLib.Application.H9Continue
