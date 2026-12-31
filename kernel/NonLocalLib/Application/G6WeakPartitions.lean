module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import NonLocalLib.Application.G6NoTies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport of assignments and convergence of restricted measures
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

variable [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [IsProbabilityMeasure ν]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → H}

omit [InnerProductSpace ℝ H] [IsProbabilityMeasure μ] in
theorem moment [SecondCountableTopology H] (hx : MemLp X 2 μ) : MemLp id 2 (μ.map X) :=
  (memLp_map_measure_iff measurable_id.aestronglyMeasurable hx.aemeasurable).mpr hx

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [BorelSpace H] in
theorem prob {X : Ω → H} (hx : AEMeasurable X μ) : IsProbabilityMeasure (μ.map X) :=
  (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance

omit [InnerProductSpace ℝ H] in
theorem price [SecondCountableTopology H] (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    (eLpNorm (X - Y) 2 μ).toReal ∈ G6Compact.transportCosts (μ.map X) (μ.map Y) := by
  let f (x : Ω) := (X x,Y x)
  have hf : AEMeasurable f μ := hx.aemeasurable.prodMk hy.aemeasurable
  refine ⟨μ.map f,prob hf,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hf
  · exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hf
  have hg : AEStronglyMeasurable (Prod.fst - Prod.snd : H × H → H) (μ.map f) :=
    (continuous_fst.sub continuous_snd).aestronglyMeasurable
  rw [eLpNorm_map_measure hg hf]
  rfl

omit [InnerProductSpace ℝ H] in
theorem distance [SecondCountableTopology H] {U : ℕ → Ω → H} (hu : ∀ n, MemLp (U n) 2 μ) (hy : MemLp Y 2 μ)
    (ht : Tendsto (fun n => (eLpNorm (U n - Y) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => G6Compact.wasserstein (μ.map (U n)) (μ.map Y)) atTop (𝓝 0) := by
  have hnn (n) : ∀ x ∈ G6Compact.transportCosts (μ.map (U n)) (μ.map Y), 0 ≤ x := by
    rintro _ ⟨π,_,_,_,rfl⟩
    exact ENNReal.toReal_nonneg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => le_csInf ⟨_,price (hu n) hy⟩ (hnn n))
    (fun n => csInf_le ⟨0,hnn n⟩ (price (hu n) hy))

theorem center_subseq [FiniteDimensional ℝ H] {U : ℕ → Ω → H}
    (hu : ∀ n, MemLp (U n) 2 μ) (hy : MemLp Y 2 μ)
    (ht : Tendsto (fun n => (eLpNorm (U n - Y) 2 μ).toReal) atTop (𝓝 0))
    (embed : I ↪ (μ.map Y).support) (v : ℕ → I → H)
    (hv : ∀ n, Best (μ.map (U n)) (v n)) :
    ∃ (ψ : ℕ → ℕ) (w : I → H), StrictMono ψ ∧ Tendsto (v ∘ ψ) atTop (𝓝 w) ∧
      Best (μ.map Y) w := by
  let _ : IsProbabilityMeasure (μ.map Y) := prob hy.aemeasurable
  let _ : ∀ n, IsProbabilityMeasure (μ.map (U n)) := fun n => prob (hu n).aemeasurable
  obtain ⟨_,_,_,h⟩ := G6Compact.stability (fun n => μ.map (U n))
    (fun n => moment (hu n)) (moment hy) embed (distance hu hy ht)
  obtain ⟨_,hc,hbest⟩ := h v hv
  obtain ⟨w,_,ψ,hψ,hw⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n : v n ∈ _)
  exact ⟨ψ,w,hψ,hw,hbest w (MapClusterPt.of_comp hψ.tendsto_atTop hw.mapClusterPt)⟩

#print axioms moment
#print axioms prob
#print axioms price
#print axioms distance
#print axioms center_subseq

end NonLocalLib.Application.G6.Clustering

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

variable [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [IsProbabilityMeasure ν]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → H}

variable {z : I → H} {label : Ω → I}

/-- Only the cells have to be measurable. Every assignment on a
finite sample has such an extension, and ties need not be resolved
consistently across samples. -/
def LabelsAt (μ : Measure Ω) (X : Ω → H) (z : I → H) (label : Ω → I) :=
  (∀ i, MeasurableSet {x | label x = i}) ∧
  ∀ᵐ x ∂μ, nearest z (X x) = dist (X x) (z (label x))

def parts (μ : Measure Ω) [IsFiniteMeasure μ] (label : Ω → I) (i : I) :
    FiniteMeasure Ω :=
  ⟨μ.restrict {x | label x = i},inferInstance⟩

def limitParts [LinearOrder I] (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → H)
    (z : I → H) (i : I) : FiniteMeasure Ω :=
  ⟨μ.restrict (Y ⁻¹' Cell z i),inferInstance⟩

omit [InnerProductSpace ℝ H] [IsProbabilityMeasure μ] in
theorem labels_exist [LinearOrder I] (hx : AEMeasurable X μ) (z : I → H) :
    ∃ l, LabelsAt μ X z l := by
  choose l hl hu using fun x => partition z (hx.mk X x)
  refine ⟨l,fun i => ?_,?_⟩
  · have he : {x | l x = i} = hx.mk X ⁻¹' Cell z i := by
      ext x
      exact ⟨fun h => (show l x = i from h) ▸ hl x,fun h => (hu x i h).symm⟩
    rw [he]
    exact hx.measurable_mk (measurable_cell z i)
  filter_upwards [hx.ae_eq_mk] with x he
  rw [he]
  exact (hl x).1

variable [MetricSpace Ω] [BorelSpace Ω] [LinearOrder I]

theorem restrictions [FiniteDimensional ℝ H] {ρ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (ρ n)]
    {f : ℕ → Ω → Ω} {V : ℕ → Ω → H} {l : ℕ → Ω → I} {v : ℕ → I → H}
    (hf : ∀ n, MeasurePreserving (f n) μ (ρ n))
    (hs : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 x))
    (hV : ∀ᵐ x ∂μ, Tendsto (fun n => V n (f n x)) atTop (𝓝 (Y x)))
    (hy : MemLp Y 2 μ) (hY : Measurable Y) (embed : I ↪ (μ.map Y).support)
    (hz : Best (μ.map Y) z) (hv : Tendsto v atTop (𝓝 z))
    (hl : ∀ n, LabelsAt (ρ n) (V n) (v n) (l n)) :
    Tendsto (fun n => parts (ρ n) (l n)) atTop (𝓝 (limitParts μ Y z)) := by
  let _ : IsProbabilityMeasure (μ.map Y) := prob hy.aemeasurable
  have hu := ae_of_ae_map hy.aemeasurable (hz.unique (moment hy) embed)
  apply tendsto_pi_nhds.mpr
  intro i
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  let F (n : ℕ) (x : Ω) := {y | l n y = i}.indicator (⇑g) (f n x)
  have hF (n) : Measurable ({y | l n y = i}.indicator (⇑g)) :=
    g.continuous.measurable.indicator ((hl n).1 i)
  have hf' (n) : ∫ x, g x ∂(parts (ρ n) (l n) i : Measure Ω) = ∫ x, F n x ∂μ := by
    change (∫ x in {y | l n y = i}, g x ∂ρ n) = _
    rw [← integral_indicator ((hl n).1 i),← (hf n).map_eq]
    exact integral_map (hf n).measurable.aemeasurable (hF n).aestronglyMeasurable
  simp_rw [hf']
  change Tendsto _ _ (𝓝 (∫ x in Y ⁻¹' Cell z i, g x ∂μ))
  rw [← integral_indicator (hY (measurable_cell z i))]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
    (Eventually.of_forall fun n =>
      ((hF n).comp (hf n).measurable).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun n => Eventually.of_forall fun x => ?_
    by_cases he : l n (f n x) = i
    · simpa only [F,indicator_of_mem (show f n x ∈ {y | l n y = i} from he)] using
        g.norm_coe_le_norm (f n x)
    rw [show F n x = 0 from indicator_of_notMem he _ ,norm_zero]
    exact norm_nonneg _
  have hp := ae_all_iff.mpr fun n => (hf n).quasiMeasurePreserving.ae (hl n).2
  filter_upwards [hu,hV,hs,hp] with x hx hX hm he
  have ha := matches_cell hx hv hX i
  by_cases h : Y x ∈ Cell z i
  · rw [indicator_of_mem (show x ∈ Y ⁻¹' Cell z i from h)]
    apply (g.continuous.continuousAt.tendsto.comp hm).congr'
    filter_upwards [ha] with n hn
    exact (indicator_of_mem (show f n x ∈ {y | l n y = i} from (hn _ (he n)).mpr h) _).symm
  rw [indicator_of_notMem (show x ∉ Y ⁻¹' Cell z i from h)]
  apply tendsto_const_nhds.congr'
  filter_upwards [ha] with n hn
  exact (indicator_of_notMem (show f n x ∉ {y | l n y = i} from
    fun hh => h ((hn _ (he n)).mp hh)) _).symm

#print axioms labels_exist
#print axioms restrictions

end NonLocalLib.Application.G6.Clustering
