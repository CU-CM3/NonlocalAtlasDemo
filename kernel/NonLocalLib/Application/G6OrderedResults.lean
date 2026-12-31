module

public import NonLocalLib.Application.G6IntrinsicSpectrum
public import NonLocalLib.Application.G6MatrixClusters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consistency of both spectral constructions with matching ordered ranks
-/

@[expose] public section
noncomputable section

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

def PartitionsAt (A : Represents C F T s) (L : Tower (weakSpace h m))
    {k : ℕ} (p : Fin (k+1) → ℕ) :=
  ClusteringLimit A L p ∧ MatrixLimit A L p ∧
    (0 ∈ range p → ∀ M : ∀ n, MatrixRows (Fin (k+1)) n,
      (∀ᶠ n in atTop, MatrixFrame A p n (M n)) →
        ∀ᶠ n in atTop, ∀ j, dataColumn true (M n) j ≠ 0)

theorem verified_ranks {p : Fin (k+1) → ℕ} (hz : ZeroLevel A)
    (hc : ClusteringLimit A L p) : PartitionsAt A L p :=
  ⟨hc,to_matrix hc,fun hp _ hm => nonzero_columns hz hp hm⟩

/-- The paper numbers ranks starting at one. Here 0 is the first
rank and k+1 is the number of clusters, so even one cluster is included. -/
def Outcomes (h : Region D μ ρ a b) (m : Bool) (C : Cloud S)
    (F : ℕ → (E → ℝ) → ℝ) (T : Matrices) (s : ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ A : Represents C F T s, Intrinsic h m ∧
    ZeroLevel A ∧ ∀ L : Tower (weakSpace h m),
      L.r 0 = 0 ∧ 0 < L.r 1 ∧ Spectral A L c ∧ (∀ k, WholeBlock A L k) ∧
      (∀ k : ℕ, PartitionsAt A L (fun i : Fin (k+1) => i.val)) ∧
      ∀ (k : ℕ) (p : Fin (k+1) → ℕ), Function.Injective p →
        (m = false ∨ 0 ∈ range p ∨
          (∀ U, GoodModes L p U → Clustering.Regular m U)) → PartitionsAt A L p

theorem Comparison.complete (V : Comparison A (weakForm D ρ m) c) (h : Region D μ ρ a b)
    (hs : ∀ n, MapsTo (S.move n) D D) (h0 : ∀ n, PositiveNull (T n)) :
    Outcomes h m C F T s c := by
  have hI : Intrinsic h m := V.intrinsic h
  obtain ⟨L⟩ := hI.2.1
  have hz := V.zero_level L h0
  refine ⟨A,hI,hz,fun L => ⟨first_zero L,next_positive L,
    V.spectral L hs,V.whole L,fun k =>
      verified_ranks hz (V.including_first L Fin.val_injective ⟨0,rfl⟩),?_⟩⟩
  intro k p hp hr
  apply verified_ranks hz
  rcases hr with rfl|hz|hr
  · exact V.ordinary L hp
  · exact V.including_first L hp hz
  exact V.partition_limit L hp hr

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem actual_matrices (C : Cloud S) (η : ℝ → ℝ) (d : ℕ) :
    originalOp (extendProfile η) d C = originalOp η d C ∧
    normalizedOp (extendProfile η) d C = normalizedOp η d C := by
  have he (n) : NonLocalLib.Kernel.RadialGraph.weight (extendProfile η) d
      (stepSize ε n) (C.x n) = NonLocalLib.Kernel.RadialGraph.weight η d (stepSize ε n) (C.x n) := by
    funext i j
    simp only [NonLocalLib.Kernel.RadialGraph.weight,extendProfile,
      max_eq_left (div_nonneg dist_nonneg (S.pos n).le)]
  unfold originalOp normalizedOp
  simp only [he,and_self]

theorem outcomes (h : Region D μ ρ a b) (C : Cloud S)
    (hs : ∀ n, MapsTo (S.move n) D D) (hε : Bandwidth (finrank ℝ E) ε)
    (hη : RadialData η (finrank ℝ E)) {e : E} (he : ‖e‖ = 1) :
    Outcomes h false C (graph14 η z ε) (originalOp η (finrank ℝ E) C)
      (rawScale (stepSize ε)) (sigma η e) ∧
    Outcomes h true C (graph16 η z ε) (normalizedOp η (finrank ℝ E) C)
      (normScale (stepSize ε)) (sigma η e / mass η (volume : Measure E)) := by
  obtain ⟨v,w⟩ := joint_spectra h C hη he
  have hz := positive_vector C hη.extend.1 (finrank ℝ E)
  have hv := v.complete h hs (fun n => (hz n).1)
  have hw := w.complete h hs (fun n => (hz n).2)
  obtain ⟨ha,hb⟩ := formulas hη hε S
  obtain ⟨hc,hd⟩ := actual_matrices C η (finrank ℝ E)
  change SamplingLimit.raw (extendProfile η) (finrank ℝ E) (pointsLaw z) (stepSize ε) = _ at ha
  rw [hc,ha] at hv
  rw [hd,hb] at hw
  exact ⟨hv,hw⟩

#print axioms verified_ranks
#print axioms Comparison.complete
#print axioms actual_matrices
#print axioms outcomes

end NonLocalLib.Application.G6.Physical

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

/-- Both graph limits on one event, using the same n+1 observations.
Ranks include multiplicities. The clustering convention matches the
continuum definitions in Sections 1.3 and 1.4 of the 2015 manuscript. -/
theorem ordered_constructions (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ sample ∂P, ∀ ε, Bandwidth (finrank ℝ E) ε →
      let z := fun i => Z i sample
      ∃ (S : Sampling μ (pointsLaw z) (stepSize ε)) (C : Cloud S),
        (∀ n i, C.x n i = z i.val) ∧
        ∀ η, RadialData η (finrank ℝ E) → ∀ e : E, ‖e‖ = 1 →
          Outcomes h false C (graph14 η z ε) (originalOp η (finrank ℝ E) C)
            (rawScale (stepSize ε)) (sigma η e) ∧
          Outcomes h true C (graph16 η z ε) (normalizedOp η (finrank ℝ E) C)
            (normScale (stepSize ε)) (sigma η e / mass η (volume : Measure E)) := by
  filter_upwards [sampled h hw] with sample hsample
  intro ε hε z
  obtain ⟨S,C,hs,hx⟩ := hsample ε hε
  exact ⟨S,C,hx,fun _ hη _ he => outcomes h C hs hε hη he⟩

-- claim: G6-t1-2@2
/-- Fixed ranks for both sides of the unnormalized construction.
The first k modes give Section 1.3 and the proof in Section 3.3.
The last clause of Outcomes also permits skipping the first mode on
both sides. It does not switch conventions between sample and limit. -/
theorem ordered_unnormalized (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ sample ∂P, ∀ ε, Bandwidth (finrank ℝ E) ε →
      let z := fun i => Z i sample
      ∃ (S : Sampling μ (pointsLaw z) (stepSize ε)) (C : Cloud S),
        (∀ n i, C.x n i = z i.val) ∧
        ∀ η, RadialData η (finrank ℝ E) → ∀ e : E, ‖e‖ = 1 →
          Outcomes h false C (graph14 η z ε) (originalOp η (finrank ℝ E) C)
            (rawScale (stepSize ε)) (sigma η e) := by
  filter_upwards [ordered_constructions h hw] with sample hsample
  intro ε hε z
  obtain ⟨S,C,hx,hh⟩ := hsample ε hε
  exact ⟨S,C,hx,fun η hη e he => (hh η hη e he).1⟩

-- claim: G6-t1-5@2
/-- The symmetric normalized construction of Section 1.4 includes
the ground mode. Its representative is a nonzero multiple of √ρ,
so no nodal-set estimate or extra regularity assumption is needed
for this convention. Projection data use one signal throughout. -/
theorem ordered_symmetric (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ sample ∂P, ∀ ε, Bandwidth (finrank ℝ E) ε →
      let z := fun i => Z i sample
      ∃ (S : Sampling μ (pointsLaw z) (stepSize ε)) (C : Cloud S),
        (∀ n i, C.x n i = z i.val) ∧
        ∀ η, RadialData η (finrank ℝ E) → ∀ e : E, ‖e‖ = 1 →
          Outcomes h true C (graph16 η z ε) (normalizedOp η (finrank ℝ E) C)
            (normScale (stepSize ε)) (sigma η e / mass η (volume : Measure E)) := by
  filter_upwards [ordered_constructions h hw] with sample hsample
  intro ε hε z
  obtain ⟨S,C,hx,hh⟩ := hsample ε hε
  exact ⟨S,C,hx,fun η hη e he => (hh η hη e he).2⟩

#print axioms ordered_constructions
#print axioms ordered_unnormalized
#print axioms ordered_symmetric

end NonLocalLib.Application.G6.Physical
