module

public import NonLocalLib.Application.G6SampleCost
public import NonLocalLib.Application.G6SimpleZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From orthonormal eigenvector matrices to cluster measures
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

open NonLocalLib.Application.G6.Clustering
variable {I : Type*} [Fintype I] [Nonempty I] [LinearOrder I] {p : I → ℕ}
    {f : ℕ → I → E → ℝ} {v : ℕ → I → Coordinates I} {l : ℕ → E → I}

abbrev MatrixRows (I : Type*) (n : ℕ) := I → EuclideanSpace ℝ (Labels n)

def dataColumn (m : Bool) {n : ℕ} (M : MatrixRows I n) :=
  feature m (fun i => ⇑(M i))

def MatrixFrame (A : Represents C F T s) (p : I → ℕ) (n : ℕ) (M : MatrixRows I n) :=
  Orthonormal ℝ M ∧ ∀ i, T n (M i) = A.value (p i) n • M i

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ]
    [LinearOrder I] [Nonempty I] [Fintype I] in
theorem on_matrix {n : ℕ} {M : MatrixRows I n} {g : I → E → ℝ}
    (he : ∀ i, coords (C.x n) (g i) = M i) :
    MatrixFrame A p n M ↔ FrameAt A p n g := by
  simp only [MatrixFrame,FrameAt,Eigenvector,he]
  exact ⟨fun h => ⟨fun i => ⟨h.1.norm_eq_one i,h.2 i⟩,h.1⟩,fun h => ⟨h.2,fun i => (h.1 i).2⟩⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ]
    [LinearOrder I] [Nonempty I] in
theorem rescale_columns (m : Bool) {n : ℕ} {M : MatrixRows I n} {g : I → E → ℝ}
    (he : ∀ i, coords (C.x n) (g i) = M i) :
    ∃ d : ℝ, 0 < d ∧ ∀ j, feature m g (C.x n j) = (d • dataColumn m M) j := by
  let r := Real.sqrt (Fintype.card (Labels n))
  have hr : 0 < r := by unfold r;positivity
  have hv (j) : tuple g (C.x n j) = r • tuple (fun i => ⇑(M i)) j := by
    ext i
    change g i (C.x n j) = r * M i j
    rw [← he i]
    change g i (C.x n j) = r * (g i (C.x n j) / r)
    rw [mul_div_cancel₀ _ hr.ne']
  refine ⟨if m then 1 else r,by split <;> positivity,fun j => ?_⟩
  rw [feature,Function.comp_apply,hv,direction_rescale m hr,Pi.smul_apply]
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ]
    [LinearOrder I] in
theorem sample_labels {n : ℕ} {M : MatrixRows I n} {g : I → E → ℝ}
    {w : I → Coordinates I} {a : Labels n → I} (he : ∀ i, coords (C.x n) (g i) = M i)
    (hw : Minimizes (dataColumn m M) w a) :
    ∃ z' l', Clustered (pointsLaw z n) (feature m g) z' l' ∧
      parts (pointsLaw z n) l' = sampleParts (pointsLaw z n) (C.x n) a := by
  obtain ⟨d,hd,hq⟩ := rescale_columns m he
  exact ⟨d • w,(hw.rescale hd).transport (C.inj n) (C.push n)
    (Clustering.square m fun _ => S.finite_mem n _).aemeasurable hq⟩

#print axioms on_matrix
#print axioms rescale_columns
#print axioms sample_labels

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

variable {S : Sampling μ (pointsLaw z) (stepSize ε)}
    {C : Cloud S} {T : Matrices} {s : ℕ → ℝ} {F : ℕ → (E → ℝ) → ℝ}
    {c : ℝ} {A : Represents C F T s} {k : ℕ}
variable {h : Region D μ ρ a b} {L : Tower (weakSpace h m)}

open NonLocalLib.Application.G6.Clustering
variable {I : Type*} [Fintype I] [Nonempty I] [LinearOrder I] {p : I → ℕ}
    {f : ℕ → I → E → ℝ} {v : ℕ → I → Coordinates I} {l : ℕ → E → I}

/-- The input is the actual finite eigenvector matrix (Euclidean
orthonormal rows), a global minimizer of the finite sum of squared
distances, and any nearest-center labels. Every limiting part has
positive mass. -/
def MatrixLimit (A : Represents C F T s) (L : Tower (weakSpace h m)) (p : I → ℕ) :=
  (∃ (M : ∀ n, MatrixRows I n) (v : ℕ → I → Coordinates I) (a : ∀ n, Labels n → I),
    (∀ᶠ n in atTop, MatrixFrame A p n (M n)) ∧
      ∀ n, Minimizes (dataColumn m (M n)) (v n) (a n)) ∧
  ∀ (M : ∀ n, MatrixRows I n) (v : ℕ → I → Coordinates I) (a : ∀ n, Labels n → I),
    (∀ᶠ n in atTop, MatrixFrame A p n (M n)) →
    (∀ n, Minimizes (dataColumn m (M n)) (v n) (a n)) →
    ∀ (φ : ℕ → ℕ), StrictMono φ →
    let W (n : ℕ) := sampleParts (pointsLaw z (φ n)) (C.x (φ n)) (a (φ n))
    (∃ (ψ : ℕ → ℕ) (W' : I → FiniteMeasure E), StrictMono ψ ∧ Tendsto (W ∘ ψ) atTop (𝓝 W')) ∧
      ∀ W', Tendsto W atTop (𝓝 W') → ContinuumClusters L p W' ∧
        ∀ i, 0 < (W' i : Measure E) univ

theorem to_matrix (hc : ClusteringLimit A L p) : MatrixLimit A L p := by
  constructor
  · obtain ⟨f,_,_,hf,_⟩ := hc.1
    let M : ∀ n, MatrixRows I n := fun n i => coords (C.x n) (f n i)
    choose v a ha using fun n => sum_minimizer (dataColumn m (M n))
    exact ⟨M,v,a,hf.mono fun _ h => (on_matrix (fun _ => rfl)).mpr h,ha⟩
  intro M v a hf hv φ hφ W
  choose g hg using fun n i => coords_onto (C.inj n) (M n i)
  have hp := hf.mono fun n h => (on_matrix (hg n)).mp h
  choose z' l' hl hw using fun n => sample_labels (hg n) (hv n)
  obtain ⟨ha,hb⟩ := hc.2 g z' l' hp hl φ hφ
  have hx : (fun n => parts (pointsLaw z (φ n)) (l' (φ n))) = W :=
    funext fun _ => hw _
  rw [hx] at ha hb
  refine ⟨ha,fun w ht => ⟨hb _ ht,?_⟩⟩
  obtain ⟨U,b,hu,_,hm,rfl⟩ := hb _ ht
  exact occupied hu.1 hm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ]
    [LinearOrder I] [Nonempty I] [BorelSpace E] in
theorem nonzero_columns (hz : ZeroLevel A) (hp : 0 ∈ range p)
    {M : ∀ n, MatrixRows I n} (hf : ∀ᶠ n in atTop, MatrixFrame A p n (M n)) :
    ∀ᶠ n in atTop, ∀ j, dataColumn true (M n) j ≠ 0 := by
  obtain ⟨i,hi⟩ := hp
  filter_upwards [hf,hz.2] with n hn h0 j
  obtain ⟨y,hy⟩ := coords_onto (C.inj n) (M n i)
  have he : Eigenvector C T n (A.value 0 n) y := by
    rw [Eigenvector,hy,← hi]
    exact ⟨hn.1.norm_eq_one i,hn.2 i⟩
  have hu : tuple (fun i => ⇑(M n i)) j ≠ 0 := by
    intro hh
    have hm : M n i j = 0 := congrArg (fun u : Coordinates I => u i) hh
    rw [← hy] at hm
    change y (C.x n j) / Real.sqrt (Fintype.card (Labels n)) = 0 at hm
    exact (div_ne_zero (h0.2 _ he j) (by positivity)) hm
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hu)) hu

#print axioms to_matrix
#print axioms nonzero_columns

end NonLocalLib.Application.G6.Physical
