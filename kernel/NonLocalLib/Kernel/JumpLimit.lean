module

public import NonLocalLib.Kernel.ClosedProbability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-!
# A functional limit criterion from resolved observations

Use the closed-set formulation of weak convergence in the local
Skorokhod J1 topology on the half-line. Finite-dimensional convergence
and a summable split-cell error replace abstract tightness criteria.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {Ω W ι : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [MeasurableSpace E] [BorelSpace E] {l : Filter ι}
    {X : ι → Ω → ℝ → E} {A : W → ℝ → E}

/-- Portmanteau upper bounds for every path-space closed set.
Outer measures allow the same statement before completing the
coordinate sigma-algebras. -/
def Weak (closed : Set (ℝ → E) → Prop) (P : Measure Ω) (X : ι → Ω → ℝ → E)
    (l : Filter ι) (Q : Measure W) (A : W → ℝ → E) :=
  ∀ C, closed C → ∀ ε > 0, ∀ᶠ i in l, P.real (X i ⁻¹' C) ≤ Q.real (A ⁻¹' C) + ε

def Resolved (P : Measure Ω) (X : ι → Ω → ℝ → E) (l : Filter ι) :=
  ∀ L > 0, ∀ ε > 0, ∀ η > 0, ∃ h ∈ Ioo (0:ℝ) ε, ∃ n, L ≤ tick h n ∧
    ∀ᶠ i in l, P.real {ω | ¬ Cells (X i ω) ε h n} ≤ η

def Observations [SecondCountableTopology E] (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ → E)
    (l : Filter ι) (Q : Measure W) [IsProbabilityMeasure Q] (A : W → ℝ → E) :=
  ∀ h > 0, ∀ n, TendstoInDistribution (fun i => sample h n ∘ X i) l
    (sample h n ∘ A) (fun _ => P) Q

variable [SecondCountableTopology E]

theorem functional (ha : ∀ᵐ w ∂Q, IsCadlag (A w))
    (hv : Observations P X l Q A) (hr : Resolved P X l) :
    Weak ClosedJ P X l Q A := by
  intro C hc ε he
  let e (j : ℕ) := 1 / ((j:ℝ)+1)
  have ep (j : ℕ) : 0 < e j := by unfold e; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he' : 0 < ε/3 := by positivity
  choose h hh n hn hs using fun j : ℕ =>
    hr ((j:ℝ)+1) (by positivity) _ (ep j) _ he'
  let D (j : ℕ) := (sample (h j) (n j) ∘ A) ⁻¹' shadow C (e j) (h j) (n j)
  have hC (j) : IsClosed (shadow C (e j) (h j) (n j)) := isClosed_closure
  have hm (j) : NullMeasurableSet (D j) Q :=
    (hv (h j) (hh j).1 (n j)).aemeasurable_limit.nullMeasurable (hC j).measurableSet
  have ho : ∀ᵐ w ∂Q, w ∉ A ⁻¹' C → ∀ᶠ j in atTop, w ∉ D j := by
    filter_upwards [ha] with w hw
    intro hw'
    obtain ⟨L,_,d,hd,hd'⟩ := outside hc hw hw'
    filter_upwards [ht.eventually (gt_mem_nhds hd),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L)] with j hj hj'
    exact hd' _ ⟨ep j,hj⟩ _ ⟨(hh j).1,(hh j).2.trans hj⟩ _
      (hj'.trans ((le_add_of_nonneg_right zero_le_one).trans (hn j)))
  obtain ⟨j,hj⟩ := (tail_upper hm ho he').exists
  have hu := eventual_upper (P := P) (Q := Q) (hv (h j) (hh j).1 (n j)) (hC j) he'
  filter_upwards [hs j,hu] with i hi hi'
  let G := (sample (h j) (n j) ∘ X i) ⁻¹' shadow C (e j) (h j) (n j)
  let B := {ω | ¬ Cells (X i ω) (e j) (h j) (n j)}
  have heq : X i ⁻¹' C ⊆ G ∪ B := by
    intro ω hω
    rcases em (Cells (X i ω) (e j) (h j) (n j)) with h'|h'
    · exact Or.inl (subset_closure ⟨X i ω,⟨hω,h'⟩,rfl⟩)
    exact Or.inr h'
  refine (measureReal_mono heq).trans ((measureReal_union_le _ _).trans ?_)
  change P.real G < Q.real (D j) + ε/3 at hi'
  change P.real B ≤ ε/3 at hi
  linarith

#print axioms functional

end NonLocalLib.Kernel.Skorokhod
