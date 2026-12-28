module

public import NonLocalLib.Application.E7FifthTranslate41
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Increment energy for general L² data

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 4–6 and 11–12.
The representative is fixed only up to null sets. The Fourier
transform is the unitary L² transform in the 2π convention.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Dissipation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R ρ H₀ m ℓ θ F : ℝ} {f g W φ : E → ℝ}

open E6Continue.Spectral E6Conservation FourierTransform SchwartzMap
variable {v : Waves E} {σ : ℝ}

def spectrum (v : Waves E) (ξ : E) := ‖(𝓕 v : Waves E) ξ‖^2

def fractional (σ : ℝ) (v : Waves E) (ξ : E) :=
  (2 * π * ‖ξ‖)^σ * spectrum v ξ

omit [Nontrivial E] in
theorem wave_norm (v : Waves E) : (∫ x, ‖v x‖^2) = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

omit [Nontrivial E] in
theorem wave_energy (v : Waves E) :
    Integrable (spectrum v) ∧ (∫ ξ, spectrum v ξ) = ‖v‖^2 := by
  have h := Lp.memLp (𝓕 v : Waves E)
  refine ⟨(memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h,?_⟩
  unfold spectrum
  rw [wave_norm,Lp.norm_fourier_eq]

omit [Nontrivial E] in
theorem packet_gap (v : Waves E) (z : E) :
    spectrum (shift z v-v) =ᵐ[volume] fun ξ => phase z ξ * spectrum v ξ := by
  unfold spectrum
  rw [fourier_sub]
  filter_upwards [shift_wave z v,Lp.coeFn_sub (𝓕 (shift z v) : Waves E)
    (𝓕 v : Waves E)] with ξ hξ he
  rw [he,Pi.sub_apply,hξ,← sub_one_mul,norm_mul,mul_pow,phase]

omit [Nontrivial E] in
theorem wave_gap (hv : ⇑v =ᵐ[volume] complexify u) (z : E) :
    (fun x => ‖(shift z v-v) x‖^2) =ᵐ[volume] fun x => (u (x+z)-u x)^2 := by
  have h : ∀ᵐ x, v (x+z) = complexify u (x+z) :=
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae hv
  filter_upwards [Lp.coeFn_sub (shift z v) v,shift_ae z v,h,hv] with x hx hx' h' h''
  rw [hx,Pi.sub_apply,hx',h',h'',complexify,complexify,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

omit [Nontrivial E] in
theorem gap (hv : ⇑v =ᵐ[volume] complexify u) (z : E) :
    Integrable (fun ξ => phase z ξ * spectrum v ξ) ∧
      (∫ ξ, phase z ξ * spectrum v ξ) = ∫ x, (u (x+z)-u x)^2 := by
  refine ⟨(wave_energy (shift z v-v)).1.congr (packet_gap v z),?_⟩
  rw [← integral_congr_ae (packet_gap v z),(wave_energy _).2,
    ← integral_congr_ae (wave_gap hv z),wave_norm]

#print axioms gap

end Dissipation

end NonLocalLib.Application.E7Fifth
