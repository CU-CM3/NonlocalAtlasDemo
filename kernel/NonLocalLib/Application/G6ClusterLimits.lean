module

public import NonLocalLib.Application.G6BlockProjection
public import NonLocalLib.Application.G6FeatureLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal quantizers and subsequential limits of spectral partitions
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : Bool}
    {U : I → Lp ℝ 2 μ}

variable [LinearOrder I] [IsProbabilityMeasure μ]

/-- A globally minimizing k-means configuration and a nearest-center
partition, allowing arbitrary assignments at equal distances. -/
def Clustered (μ : Measure Ω) (X : Ω → Coordinates I) (z : I → Coordinates I) (l : Ω → I) :=
  Best (μ.map X) z ∧ LabelsAt μ X z l

theorem clustered_exists {X : Ω → Coordinates I} (hx : MemLp X 2 μ) :
    ∃ z l, Clustered μ X z l := by
  let _ := prob hx.aemeasurable
  obtain ⟨z,hz⟩ := G6Compact.attained (I:=I) (moment hx)
  obtain ⟨l,hl⟩ := labels_exist hx.aemeasurable z
  exact ⟨z,l,hz,hl⟩

variable [MetricSpace Ω] [BorelSpace Ω]

/-- No Lipschitz estimate for the normalization at zero is assumed. -/
theorem cluster_subseq {ρ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (ρ n)]
    {f : ℕ → Ω → Ω} {g : ℕ → I → Ω → ℝ} {V : ℕ → I → Lp ℝ 2 μ}
    {l : ℕ → Ω → I} {v : ℕ → I → Coordinates I}
    (hf : ∀ n, MeasurePreserving (f n) μ (ρ n))
    (hs : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 x))
    (hg : ∀ n i, MemLp (g n i) 2 (ρ n))
    (he : ∀ n i, ⇑(V n i) =ᵐ[μ] g n i ∘ f n)
    (ht : ∀ i, Tendsto (fun n => V n i) atTop (𝓝 (U i))) (hr : Regular m U)
    (hu : Orthonormal ℝ U) (hb : ∀ n, Clustered (ρ n) (feature m (g n)) (v n) (l n)) :
    ∃ (ψ : ℕ → ℕ) (z : I → Coordinates I), StrictMono ψ ∧
      Best (μ.map (feature m (canonical U))) z ∧
      Tendsto (fun n => parts (ρ (ψ n)) (l (ψ n))) atTop
        (𝓝 (limitParts μ (feature m (canonical U)) z)) := by
  obtain ⟨φ,hφ,hpt,hlim⟩ := feature_limit (f:=fun n i => g n i ∘ f n) he ht hr
  let Y := feature m (canonical U)
  let X n := feature m (g (φ n)) ∘ f (φ n)
  have hy : MemLp Y 2 μ := square m fun i => Lp.memLp (U i)
  have hx (n) : MemLp (X n) 2 μ :=
    (square m (hg (φ n))).comp_measurePreserving (hf (φ n))
  have hc (n) : Best (μ.map (X n)) (v (φ n)) := by
    have ha : AEMeasurable (feature m (g (φ n))) (μ.map (f (φ n))) := by
      rw [(hf _).map_eq]
      exact (square m (hg (φ n))).aemeasurable
    unfold X
    rw [← ha.map_map_of_aemeasurable (hf _).measurable.aemeasurable,(hf _).map_eq]
    exact (hb _).1
  obtain ⟨embed⟩ := adequate m hu
  obtain ⟨ψ,z,hψ,hz,hb'⟩ := center_subseq hx hy hlim embed _ hc
  have hw := hφ.comp hψ
  refine ⟨φ ∘ ψ,z,hw,hb',?_⟩
  exact restrictions (V:=fun n => feature m (g (φ (ψ n)))) (v:=v ∘ φ ∘ ψ)
    (l:=l ∘ φ ∘ ψ) (fun n => hf (φ (ψ n)))
    (hs.mono fun _ h => h.comp hw.tendsto_atTop)
    (hpt.mono fun _ h => h.comp hψ.tendsto_atTop) hy (feature_meas _ _) embed hb' hz
    (fun n => (hb _).2)

#print axioms clustered_exists
#print axioms cluster_subseq

end NonLocalLib.Application.G6.Clustering

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator
open scoped RealInnerProductSpace

open Neumann
open scoped ContDiff
variable {m : Bool} {u v : E → ℝ} {g j : E → E}

variable {S : Sampling μ (pointsLaw z) (stepSize ε)}
    {C : Cloud S} {T : Matrices} {s : ℕ → ℝ} {F : ℕ → (E → ℝ) → ℝ}
    {c : ℝ} {A : Represents C F T s} {k : ℕ}
variable {h : Region D μ ρ a b} {L : Tower (weakSpace h m)}

open NonLocalLib.Application.G6.Clustering
variable {I : Type*} [Fintype I] [Nonempty I] [LinearOrder I] {p : I → ℕ}
    {f : ℕ → I → E → ℝ} {v : ℕ → I → Coordinates I} {l : ℕ → E → I}

def GoodModes (L : Tower (weakSpace h m)) (p : I → ℕ)
    (U : I → Lp ℝ 2 μ) :=
  Orthonormal ℝ U ∧ ∀ i, U i ∈ L.space (L.r (p i))

def ContinuumClusters (L : Tower (weakSpace h m)) (p : I → ℕ)
    (W : I → FiniteMeasure E) :=
  ∃ (U : I → Lp ℝ 2 μ) (w : I → Coordinates I),
    GoodModes L p U ∧ Regular m U ∧ Best (μ.map (feature m (canonical U))) w ∧
    W = limitParts μ (feature m (canonical U)) w

/-- Both assertions are about the k restrictions in the original
domain. Limits retain their actual masses, with no renormalization. -/
def ClusteringLimit (A : Represents C F T s) (L : Tower (weakSpace h m)) (p : I → ℕ) :=
  (∃ (f : ℕ → I → E → ℝ) (v : ℕ → I → Coordinates I) (l : ℕ → E → I),
    (∀ᶠ n in atTop, FrameAt A p n (f n)) ∧
      ∀ n, Clustered (pointsLaw z n) (feature m (f n)) (v n) (l n)) ∧
  ∀ (f : ℕ → I → E → ℝ) (v : ℕ → I → Coordinates I) (l : ℕ → E → I),
    (∀ᶠ n in atTop, FrameAt A p n (f n)) →
    (∀ n, Clustered (pointsLaw z n) (feature m (f n)) (v n) (l n)) →
    ∀ (φ : ℕ → ℕ), StrictMono φ →
    let W (n : ℕ) := parts (pointsLaw z (φ n)) (l (φ n))
    (∃ (ψ : ℕ → ℕ) (W' : I → FiniteMeasure E), StrictMono ψ ∧ Tendsto (W ∘ ψ) atTop (𝓝 W')) ∧
      ∀ W', Tendsto W atTop (𝓝 W') → ContinuumClusters L p W'

theorem Comparison.partition_limit (V : Comparison A (weakForm D ρ m) c)
    (L : Tower (weakSpace h m)) (hp : Function.Injective p)
    (hr : ∀ U, GoodModes L p U → Regular m U) :
    ClusteringLimit A L p := by
  constructor
  · obtain ⟨f,hf⟩ := frames A hp
    choose v l hl using fun n => clustered_exists (square m (fun i => S.finite_mem n (f n i)))
    exact ⟨f,v,l,hf,hl⟩
  intro f v l hf hv φ hφ W
  obtain ⟨χ,U,hχ,hu,hh⟩ := V.frame L hf hφ
  let ξ := φ ∘ χ
  have hm : GoodModes L p U := ⟨hu,fun i => (hh i).1⟩
  have he (n i) : ⇑(lifted S (ξ n) (f (ξ n) i)) =ᵐ[μ] f (ξ n) i ∘ S.move (ξ n) :=
    ((S.finite_mem _ _).comp_measurePreserving (S.push _)).coeFn_toLp
  obtain ⟨ψ,w,hψ,hw,ht⟩ := cluster_subseq (g:=f ∘ ξ) (l:=l ∘ ξ) (v:=v ∘ ξ)
    (fun n => S.push (ξ n)) (S.stagnates.mono fun _ h => h.comp (hφ.comp hχ).tendsto_atTop)
    (fun n i => S.finite_mem (ξ n) (f (ξ n) i)) he (fun i => (hh i).2)
    (hr _ hm) hu (fun n => hv (ξ n))
  have he' : Tendsto (W ∘ (χ ∘ ψ)) atTop (𝓝 (limitParts μ (feature m (canonical U)) w)) := ht
  exact ⟨⟨_,_,hχ.comp hψ,he'⟩,fun _ ht' =>
    ⟨U,w,hm,hr _ hm,hw,tendsto_nhds_unique (ht'.comp (hχ.comp hψ).tendsto_atTop) he'⟩⟩

theorem Comparison.ordinary (V : Comparison A (weakForm D ρ false) c)
    (L : Tower (weakSpace h false)) (hp : Function.Injective p) : ClusteringLimit A L p :=
  V.partition_limit L hp (fun _ _ h => Bool.noConfusion h)

#print axioms Comparison.partition_limit
#print axioms Comparison.ordinary

end NonLocalLib.Application.G6.Physical
