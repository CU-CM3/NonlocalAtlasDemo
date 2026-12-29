module
public import NonLocalLib.Application.P19TraceCarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Projected jump mass is bounded by the line variations even before global trace integrability
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}
variable {T : TraceCarrier k U w}

theorem MatchesOne.trace_budget (hm : MatchesOne T e) (F : SectionsFor U w e) :
    ∀ᵐ z : Screen e ∂volume,
      (∫⁻ t, ENNReal.ofReal ‖T.read e (point e z t)‖ ∂fiber T.set e z) ≤
        ENNReal.ofReal (F.majorant z) := by
  filter_upwards [hm.atoms F,F.law] with z hz hl
  calc
    _ = ∫⁻ t in chord T.set e z, ENNReal.ofReal ‖atomValue (F.sites z) (F.atoms z) t‖
        ∂Measure.count := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (T.charts.borel.preimage
        (show Measurable (point e z) by unfold NonLocalLib.Kernel.Slicing.point; fun_prop))] with t ht
      rw [hz t ht]
    _ ≤ ∫⁻ t, ENNReal.ofReal ‖atomValue (F.sites z) (F.atoms z) t‖ ∂Measure.count :=
      setLIntegral_le_lintegral _ _
    _ = ∫⁻ t in F.sites z, ENNReal.ofReal ‖F.atoms z t‖ ∂Measure.count := by
      rw [← lintegral_indicator hl.1.countable.measurableSet]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ F.sites z <;> simp [atomValue,ht]
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hl.1.surface.norm
        (Eventually.of_forall fun _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        ((le_add_of_nonneg_left (integral_nonneg (fun _ => norm_nonneg _))).trans hl.2)

theorem MatchesOne.read_integrable (hm : MatchesOne T e) (F : SectionsFor U w e)
    (hd : d = k+1) (he : ‖e‖ = 1) :
    Integrable (T.read e) (projected k T.set T.normal e) := by
  have hq : Module.finrank ℝ (Body d) = k+1 := by simpa [Body] using hd
  obtain ⟨_,hs⟩ := T.charts.disintegrate hq he (T.read_measurable e).norm.ennreal_ofReal
  refine ⟨(T.read_measurable e).aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  rw [← hs]
  refine (lintegral_mono_ae (hm.trace_budget F)).trans_lt ?_
  exact (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal
    (le_abs_self (F.majorant z)))).trans_lt (by
      simpa only [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm _).mp F.finite.2)

theorem MatchesOne.product_integrable (hm : MatchesOne T e) (F : SectionsFor U w e)
    (hd : d = k+1) (he : ‖e‖ = 1) :
    IntegrableOn (fun x => ⟪T.jump x,e⟫ * ⟪T.normal x,e⟫) T.set (surface k (Body d)) := by
  have hi := hm.read_integrable F hd he
  have hn : Measurable (fun x => ENNReal.ofReal |⟪T.normal x,e⟫|) :=
    ((continuous_abs (G:=ℝ)).measurable.comp (dot_measurable T.charts.normal e)).ennreal_ofReal
  rw [projected,integrable_withDensity_iff_integrable_smul' hn
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul,TraceCarrier.read,sign_factor]

#print axioms MatchesOne.trace_budget
#print axioms MatchesOne.read_integrable
#print axioms MatchesOne.product_integrable

end NonLocalLib.Application.P19.BoundedDeformation
