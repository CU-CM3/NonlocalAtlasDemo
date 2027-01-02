module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierJoint
public import NonLocalLib.Application.G8PowerBarrierUniform
public import NonLocalLib.Application.G8PowerBarrierLaws
public import NonLocalLib.Application.G8PowerBarrierIsolate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · the connected Lipschitz case with no range or uniqueness hypothesis
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure (Debias.law f)] {Z : ℕ → X → Vec d}

variable [Fintype ι] [NeZero d] {M A U : ℝ} {Ω : Set (Vec d)}

-- claim: G8-t4-1@2
/-- The connected-domain version, expressed directly using the distance
to the label set. Small neighborhoods of the boundary are open epigraphs
in the sense of LipschitzBoundary. The probability bound includes failure
of existence or uniqueness on the graph. -/
theorem connected_label_regularity
    (S : Sample P (Debias.law f) Z) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hcBoundary : LipschitzBoundary Ω)
    (hl : ∀ j, L j ∈ Ω) (hi : Function.Injective L)
    (hf : Measurable f) (hF : ContDiffOn ℝ 1 f Ω) (hout : ∀ x ∉ Ω, f x = 0)
    (hlo : 0 < b) (hbd : ∀ x ∈ Ω, f x ∈ Icc b F)
    (hγ : ContinuousOn γ (Ω \ range L)) (hpos : ∀ x ∈ Ω \ range L, 0 < γ x)
    (hp : 0 < p) (hr : 0 < R) (hw : ∀ y ∈ Ω \ range L, infDist y (range L) ≤ R →
      γ y = 1+(p/infDist y (range L))^α)
    (hη : Voids.Profile η) (hm : Measurable η) (h2 : η 2 = 0)
    (ha : 0 ≤ α) (hβ : 0 < β) (he : β < α+2-d) (g : ι → ℝ) (i : ι) :
    ∃ c > 0, ∃ J > 0, ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ n : ℕ, 1 ≤ n*h^d →
      P.real {ω | ¬ Every (fun k => Z k ω) L g i n η h γ α β C} ≤
        J*n*Real.exp (-(c*n*h^(d+2))) := by
  obtain ⟨κ,hκ,hI⟩ := uniform ho hb hcBoundary
  have hU : 0 < F := hlo.trans_le (le_trans (hbd _ (hl i)).1 (hbd _ (hl i)).2)
  obtain ⟨hμ,hu⟩ := support ho hU.le (fun x hx => (hbd x hx).2) hout
  have hμ' : ∀ᵐ y ∂volume.restrict Ω, b ≤ f y := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    exact (hbd _ hy).1
  obtain ⟨r,D,H⟩ := isolate ho (hl i) hp ha hr hw hlo hbd (hF.contDiffAt (ho.mem_nhds (hl i)))
  let M := ∑ i, |g i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hg (j : ι) : |g j| ≤ M :=
    Finset.single_le_sum (f := fun i => |g i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  exact connected_estimate S hf hU hu ho hc hμ hκ hI hlo hμ' hl hi hγ hpos H
    (radial_profile hη hm h2) hη hβ he hM hg

#print axioms connected_label_regularity

-- claim: G8-t4-1@2
/-- Simultaneous control at one label. The local assumptions suffice for
bounded or vertex-unique solutions. The connected Lipschitz assumptions
give existence and uniqueness on the graph, and cover every solution. -/
theorem label_estimates (S : Sample P (Debias.law f) Z)
    (ho : IsOpen Ω) (hl : ∀ j, L j ∈ Ω) (hi : Function.Injective L)
    (hf : Measurable f) (hγ : ContinuousOn γ (Ω \ range L))
    (hη : Voids.Profile η) (hm : Measurable η) (h2 : η 2 = 0)
    (hβ : 0 < β) (he : β < α+2-d) (g : ι → ℝ) (i : ι) :
    (∀ U M R p b F D : ℝ, 0 < U → (∀ᵐ y ∂volume, f y ≤ U) →
      Local L i γ f R p α b F D → 0 ≤ M → (∀ j, |g j| ≤ M) →
      ∃ c > 0, ∃ J > 0, ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ n : ℕ, 1 ≤ n*h^d →
        P.real {ω | ¬ Regular (fun k => Z k ω) L g i n η h γ α β M C} ≤
          J*n*Real.exp (-(c*n*h^(d+2)))) ∧
    (∀ b F p R : ℝ, Bornology.IsBounded Ω → IsPreconnected Ω → LipschitzBoundary Ω →
      ContDiffOn ℝ 1 f Ω → (∀ x ∉ Ω, f x = 0) → 0 < b → (∀ x ∈ Ω, f x ∈ Icc b F) →
      (∀ x ∈ Ω \ range L, 0 < γ x) → 0 < p → 0 < R →
      (∀ y ∈ Ω \ range L, infDist y (range L) ≤ R → γ y = 1+(p/infDist y (range L))^α) →
      0 ≤ α →
      ∃ c > 0, ∃ J > 0, ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ n : ℕ, 1 ≤ n*h^d →
        P.real {ω | ¬ Every (fun k => Z k ω) L g i n η h γ α β C} ≤
          J*n*Real.exp (-(c*n*h^(d+2)))) := by
  constructor
  · intro U M R p b F D hU hu H hM hg
    exact label_regularity S hf hU hu ho hl hi hγ H (radial_profile hη hm h2) hη hβ he hM hg
  · intro b F p R hb hc hbd hF hout hlo hu hpos hp hr hw ha
    exact connected_label_regularity S ho hb hc hbd hl hi hf hF hout hlo hu hγ hpos
      hp hr hw hη hm h2 ha hβ he g i

#print axioms label_estimates

end NonLocalLib.Application.G8.PowerBarrier
