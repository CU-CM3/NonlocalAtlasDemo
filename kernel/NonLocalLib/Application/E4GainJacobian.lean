module

public import NonLocalLib.Application.E4GainVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Haar Jacobian and the scaled density
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]
theorem jacobian (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (hR : 0 < R) :
    Maps (chart o hR) μ μ (R^(-dim E)) := by
  refine ⟨by positivity,(chart o hR).measurableEmbedding,(chart o hR).measurable,?_⟩
  have h := measurePreserving_add_left μ o
  change Measure.map ((fun x => o+x) ∘ (fun y : E => R • y)) μ = _
  rw [← Measure.map_map h.measurable (measurable_const_smul R),
    Measure.map_addHaar_smul μ hR.ne',Measure.map_smul _ h.measurable.aemeasurable,
    h.map_eq,abs_of_pos (by positivity),rpow_neg hR.le,dim,rpow_natCast]

theorem chart_map (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (hR : 0 < R) :
    Maps (chart o hR) (μ.restrict (ball (0:E) 1)) (μ.restrict (ball o R)) (R^(-dim E)) :=
  (jacobian μ o hR).restrict measurableSet_ball (chart_one o hR)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem zoom_density (u : E → ℝ) (o : E) (hR : 0 < R) (hH : 0 < H) (p a : ℝ) :
    density p a (zoom u o hR H) =
      fun z => R^a/H^p * density p a u (Prod.map (chart o hR) (chart o hR) z) := by
  funext z
  simp only [density,zoom,Prod.map_fst,Prod.map_snd,← sub_div,abs_div,abs_of_pos hH,
    div_rpow (abs_nonneg _) hH.le]
  rw [chart_rad o hR a z.1 z.2]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem zoom_space {ν τ : Measure E} [SFinite ν] [SFinite τ]
    (hu : Space τ p a u) (hR : 0 < R) (hH : 0 < H)
    (hm : Maps (chart o hR) ν τ c) : Space ν p a (zoom u o hR H) := by
  refine ⟨(hu.measurable.comp hm.emb.measurable).div_const _,?_,?_⟩
  · refine ((hm.int hu.finite).div_const (H^p)).congr ?_
    filter_upwards with x
    simp only [zoom,abs_div,abs_of_pos hH,div_rpow (abs_nonneg _) hH.le]
  rw [zoom_density u o hR hH]
  exact (hm.square.int hu.seminorm).const_mul _

end NonLocalLib.Application.E4.Gain
