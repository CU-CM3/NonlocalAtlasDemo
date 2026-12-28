module

public import NonLocalLib.Application.E7FifthSlice41
public import NonLocalLib.Application.E6Conservation
public import NonLocalLib.Application.E6ContinueDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import NonLocalLib.Application.E6ContinueFourierCore
public import Mathlib.Analysis.Fourier.LpSpace
/-!
# E7 · Translation phases for arbitrary square-integrable data

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 4–6 and 11–12.
Schwartz translation and the unitary Fourier transform extend the
phase formula to L². Use convergence in measure on both sides to
make the multiplier identity independent of all representatives.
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

def shift (z : E) : Waves E →ₗᵢ[ℂ] Waves E :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume z)

omit [Nontrivial E] in
theorem shift_ae (z : E) (v : Waves E) :
    ⇑(shift z v) =ᵐ[volume] fun x => v (x+z) :=
  Lp.coeFn_compMeasurePreserving _ _

omit [Nontrivial E] in
theorem shift_schwartz (z : E) (g : 𝓢(E,ℂ)) :
    shift z (g.toLp 2 volume) = (compSubConstCLM ℝ (-z) g).toLp 2 := by
  apply Lp.ext
  have h : ∀ᵐ x, (g.toLp 2 volume) (x+z) = g (x+z) :=
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae
    (g.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume)
  filter_upwards [shift_ae z (g.toLp 2 volume),h,
    (compSubConstCLM ℝ (-z) g).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume]
    with x hx hx' hx''
  rw [hx,hx'',compSubConstCLM_apply,sub_neg_eq_add]
  exact hx'

omit [Nontrivial E] in
theorem shift_base (z : E) (g : 𝓢(E,ℂ)) :
    ⇑(𝓕 (shift z (g.toLp 2 volume)) : Waves E) =ᵐ[volume] fun ξ =>
      (fourierChar ⟪z,ξ⟫ : ℂ) * (𝓕 (g.toLp 2 volume) : Waves E) ξ := by
  rw [shift_schwartz,toLp_fourier_eq,toLp_fourier_eq]
  filter_upwards [(𝓕 g).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume,
    (𝓕 (compSubConstCLM ℝ (-z) g)).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume]
    with ξ h h'
  have he : ⇑(compSubConstCLM ℝ (-z) g) = g ∘ (fun x => x+z) := by
    funext x
    rw [compSubConstCLM_apply,sub_neg_eq_add]
    rfl
  rw [h,h',SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,he,wave_shift]

omit [Nontrivial E] in
theorem shift_wave (z : E) (v : Waves E) :
    ⇑(𝓕 (shift z v) : Waves E) =ᵐ[volume] fun ξ =>
      (fourierChar ⟪z,ξ⟫ : ℂ) * (𝓕 v : Waves E) ξ := by
  let P := fun w : Waves E => ⇑(𝓕 (shift z w) : Waves E) =ᵐ[volume] fun ξ =>
    (fourierChar ⟪z,ξ⟫ : ℂ) * (𝓕 w : Waves E) ξ
  apply DenseRange.induction_on (p:=P)
    (denseRange_toLpCLM (p:=2) ENNReal.ofNat_ne_top) v
  · apply IsSeqClosed.isClosed
    intro seq w hs hlim
    have hc : Continuous (fun v : Waves E => 𝓕 v) := continuous_fourier
    have h₁ := ((hc.comp (shift z).continuous).tendsto w).comp hlim
    obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
    have h₂ := ((hc.tendsto w).comp hlim).comp hk.tendsto_atTop
    obtain ⟨j,hj,hj'⟩ := (tendstoInMeasure_of_tendsto_Lp h₂).exists_seq_tendsto_ae
    have ha : ∀ᵐ ξ, ∀ n : ℕ, 𝓕 (shift z (seq n)) ξ =
        (fourierChar ⟪z,ξ⟫ : ℂ) * 𝓕 (seq n) ξ :=
      ae_all_iff.mpr (fun n => hs n)
    filter_upwards [hk',hj',ha] with ξ hξ hξ' he
    exact tendsto_nhds_unique (hξ.comp hj.tendsto_atTop)
      ((hξ'.const_mul (fourierChar ⟪z,ξ⟫ : ℂ)).congr'
        (Eventually.of_forall fun n => (he (k (j n))).symm))
  intro g
  exact shift_base z g

#print axioms shift_wave

end Dissipation

end NonLocalLib.Application.E7Fifth
