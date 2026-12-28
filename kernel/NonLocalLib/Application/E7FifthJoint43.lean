module

public import NonLocalLib.Application.E7FifthEdge43
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The dissipation as one nonnegative space-time integral

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
Both orientations of every spatial pair are included. The normalization
comes from the exact Fourier isometry.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Entropy
open Dissipation E6Continue.Spectral E7Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {H h g W : ℝ → ℝ} {v A₀ J P : E → ℝ} {G : E → E} {w : Waves E}

variable {V : ℝ → E → ℝ} {G₀ : ℝ → E → E} {W₀ : ℝ → Waves E}

variable {m d B₀ : ℕ → ℝ} {Q : ℕ → E → ℝ} {F V₀ : ℕ → ℝ → E → ℝ}
    {G₁ : ℕ → ℝ → E → E} {W₁ : ℕ → ℝ → Waves E}

def density (s : ℝ) (U : ℝ → E → ℝ) (p : ℝ × E × E) :=
  coefficient E (2-2*s) * diff (Dissipation.order E s) (U p.1) p.2

theorem density_nn (hs : Orders E s) (U : ℝ → E → ℝ) (p : ℝ × E × E) :
    0 ≤ density s U p := mul_nonneg (coefficient_pos hs.power).le (diff_nn _ _ _)

theorem density_meas (s : ℝ) (h : Measurable (Function.uncurry U)) :
    Measurable (density s U) := by
  have h₁ : Measurable (fun p : ℝ × E × E => U p.1 p.2.1) :=
    h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h₂ : Measurable (fun p : ℝ × E × E => U p.1 p.2.2) :=
    h.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact measurable_const.mul
    ((((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)).norm.pow_const
      _).mul ((h₁.sub h₂).pow_const _))

theorem Strip.physical (hu : Strip s δ μ T B U V G₀ W₀) (hs : Orders E s) :
    ∀ᵐ t ∂clock T, Integrable (fun p => density s U (t,p)) (pairs E) ∧
      (∫ p, density s U (t,p) ∂pairs E) = waveTotal s W₀ t := by
  filter_upwards [hu.smooth] with t ht
  obtain ⟨_,_,_,h⟩ := ht
  obtain ⟨hi,he⟩ := calibrated_jump hs.power exponents h.meas h.wave h.spectral
  refine ⟨hi.const_mul (coefficient E (2-2*s)),?_⟩
  simp only [density,integral_const_mul]
  exact he

theorem Strip.joint (hu : Strip s δ μ T B U V G₀ W₀) (hs : Orders E s)
    (hd : 0 < δ) (hm : 0 < μ) :
    Integrable (density s U) ((clock T).prod (pairs E)) ∧
    (∫ p, density s U p ∂(clock T).prod (pairs E)) ≤ total μ (U 0)-total μ (U T) := by
  have hi : Integrable (density s U) ((clock T).prod (pairs E)) := by
    refine (integrable_prod_iff (density_meas _ hu.path.meas).aestronglyMeasurable).mpr
      ⟨(hu.physical hs).mono fun _ h => h.1,?_⟩
    apply (hu.separate hs hd hm).2.congr
    filter_upwards [hu.physical hs] with t ht
    simp only [Real.norm_of_nonneg (density_nn hs _ _),ht.2]
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi,integral_congr_ae (show
    (fun t => ∫ p, density s U (t,p) ∂pairs E) =ᵐ[clock T] waveTotal s W₀ from
      (hu.physical hs).mono fun _ h => h.2)]
  have hn : 0 ≤ ∫ t, localTotal μ U G₀ t ∂clock T := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact integral_nonneg (hu.local_nn hm ht)
  linarith only [hu.energy hs hd hm,mul_nonneg hd.le hn]

#print axioms Strip.joint

end Entropy

end NonLocalLib.Application.E7Fifth
