module

public import NonLocalLib.Application.E7FifthBalance32
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Integrating the chain rule on a time strip

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
Only an integrable time derivative and almost-everywhere absolute
continuity in time are used. The common height B is allowed to be
larger than the sharp bound supplied by the initial data.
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

abbrev clock (T : ℝ) := volume.restrict (Ioc (0:ℝ) T)

structure Path (T B : ℝ) (U V : ℝ → E → ℝ) : Prop where
  length : 0 < T
  meas : Measurable (Function.uncurry U)
  range : ∀ t ∈ Icc (0:ℝ) T, ∀ x, U t x ∈ Icc (0:ℝ) B
  int : ∀ t ∈ Icc (0:ℝ) T, Integrable (U t)
  derivative : Integrable (Function.uncurry V) ((clock T).prod volume)
  path : ∀ᵐ x, AbsolutelyContinuousOnInterval (fun t => U t x) 0 T ∧
    ∀ᵐ t ∂clock T, HasDerivAt (fun r => U r x) (V t x) t

theorem Law.lip (hh : Law B H h g) :
    ∃ K : ℝ≥0, LipschitzOnWith K H (Icc (0:ℝ) B) := by
  obtain ⟨K,hK,h'⟩ := hh.control
  refine ⟨⟨K,hK⟩,(convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le
    (fun x hx => (hh.first x hx).differentiableAt) ?_⟩
  intro x hx
  rw [(hh.first x hx).deriv]
  exact h' _ hx

omit [Nontrivial E] in
theorem Path.endpoint (hp : Path T B U V) (hh : Law B H h g) (ht : t ∈ Icc (0:ℝ) T) :
    Integrable (fun x => H (U t x)) := by
  obtain ⟨K,hK⟩ := hh.lip
  have hr := hp.range t ht
  have hm : Measurable (U t) := hp.meas.comp (measurable_const.prodMk measurable_id)
  have hm' : Measurable (H ∘ U t) :=
    hh.continuous.domRestrict.measurable.comp (hm.subtype_mk (h:=hr))
  refine ((hp.int _ ht).norm.const_mul (K:ℝ)).mono' hm'.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) B := ⟨le_rfl,(hr x).1.trans (hr x).2⟩
  have he := hK.dist_le_mul _ (hr x) 0 h₀
  rw [hh.zero,dist_zero_right,dist_zero_right] at he
  exact he

omit [Nontrivial E] in
theorem Path.rate_int (hp : Path T B U V) (hh : Law B H h g) :
    Integrable (fun p : ℝ × E => h (U p.1 p.2) * V p.1 p.2)
      ((clock T).prod volume) := by
  obtain ⟨K,hK,h'⟩ := hh.control
  refine hp.derivative.bdd_mul (hh.meas.comp hp.meas).aestronglyMeasurable (c:=K) ?_
  have ha : ∀ᵐ p ∂(clock T).prod (volume : Measure E), p.1 ∈ Ioc (0:ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  exact ha.mono (fun p ht => h' _ (hp.range p.1 (Ioc_subset_Icc_self ht) p.2))

omit [Nontrivial E] in
theorem Path.change (hp : Path T B U V) (hh : Law B H h g) :
    (∫ z, rate (U z) (V z) h ∂clock T) = (∫ x, H (U T x)) - ∫ x, H (U 0 x) := by
  have hi := hp.rate_int hh
  unfold rate
  rw [integral_integral_swap hi,
    ← integral_sub (hp.endpoint hh ⟨hp.length.le,le_rfl⟩)
      (hp.endpoint hh ⟨le_rfl,hp.length.le⟩)]
  apply integral_congr_ae
  filter_upwards [hp.path] with x hx
  obtain ⟨K,hK⟩ := hh.lip
  have hm : MapsTo (fun t => U t x) (uIcc (0:ℝ) T) (Icc (0:ℝ) B) := by
    rw [uIcc_of_le hp.length.le]
    exact fun t ht => hp.range t ht x
  have he := (hK.comp_absolutelyContinuousOnInterval hm hx.1).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hp.length.le] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [hx.2,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  exact ((hh.first _ (hp.range t (Ioc_subset_Icc_self ht') x)).comp t ht).deriv.symm

#print axioms Path.change

end Entropy

end NonLocalLib.Application.E7Fifth
