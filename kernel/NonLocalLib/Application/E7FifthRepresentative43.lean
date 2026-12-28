module

public import NonLocalLib.Application.E7FifthPartial43
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Constructing the L² limit representative

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
Mass and the sharp height estimate give the intermediate L²
control, then Fatou gives the limiting slices. No Fourier or
energy convergence of the approximating sequence is assumed.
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

theorem Approximation.choose (h : Approximation s T A a m d B₀ U F V₀ G₁ W₁)
    (hs : Orders E s) (ha : 0 < a)
    (hL : 0 ≤ L) (h₀ : ∀ i, ∀ᵐ x, F i 0 x ≤ L) :
    ∃ W₀ : ℝ → Waves E, ∀ᵐ t ∂clock T, ⇑(W₀ t) =ᵐ[volume] complexify (U t) := by
  classical
  have hT := (h.strips 0).path.length
  have hm := h.start.mass_tendsto ha (fun i => (h.strips i).path.int _ ⟨le_rfl,hT.le⟩)
  have hv : ∀ᵐ t ∂clock T, MemLp (complexify (U t)) 2 volume := by
    filter_upwards [Measure.ae_ae_of_ae_prod h.spacetime,ae_restrict_mem measurableSet_Ioc]
      with t ht ht'
    have hi (i : ℕ) := (h.strips i).square_bound hs (h.visc i) (h.pos i) ht' hL (h₀ i)
    have hx : Measurable (U t) := h.meas.comp (measurable_const.prodMk measurable_id)
    have he := pass_budget (fun i => (hi i).1) (fun _ _ => sq_nonneg _)
      (hx.pow_const (2:ℕ)) (fun _ => sq_nonneg _) (ht.mono (fun _ h => h.pow 2))
      (fun i => (hi i).2) (hm.const_mul L)
    have hx' : Measurable (complexify (U t)) := Complex.continuous_ofReal.measurable.comp hx
    rw [memLp_two_iff_integrable_sq_norm hx'.aestronglyMeasurable]
    simpa only [complexify,Complex.norm_real,Real.norm_eq_abs,sq_abs] using! he.1
  let w := fun t => if ht : MemLp (complexify (U t)) 2 volume then ht.toLp _ else (0:Waves E)
  refine ⟨w,?_⟩
  filter_upwards [hv] with t ht
  simp only [w,dite_eq_left ht]
  exact ht.coeFn_toLp

#print axioms Approximation.choose

end Entropy

end NonLocalLib.Application.E7Fifth
