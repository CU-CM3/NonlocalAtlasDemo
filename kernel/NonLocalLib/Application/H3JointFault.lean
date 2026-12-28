module

public import NonLocalLib.Application.H3CountSchedule
public import NonLocalLib.Kernel.ClockSections
public import NonLocalLib.Kernel.ClockCutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · Measurable cover of the clock-dependent failure event

The countable choices of a starting index and a block length
select the corresponding spatial block on the other factor of the
product experiment. No independence across the selected blocks is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping
open Skorokhod
open IndependentLimits Clock Payoff
open InverseClock Renewal

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

variable {N : ℝ → ℕ} {u : ℕ → ℝ} {s t h : ℝ}

variable {K : ℝ → E →L[ℝ] E} [SecondCountableTopology (E →L[ℝ] E)]

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b : ℕ → ℝ} {q : ℝ → ℝ} {c β : ℝ}

def jointFault (Y : ℕ → Ω → E) (F : E ≃L[ℝ] E) (J : ℕ → G → ℝ) (c a h : ℝ) (n : ℕ) :=
  {p : Ω × G | p.1 ∈ fault Y F (indices J c p.2) a h n}

omit [IsProbabilityMeasure P] [SecondCountableTopology (E →L[ℝ] E)] in
theorem Sample.joint_measurable (p : Sample P Y) (hm : ∀ i, Measurable (J i))
    (F : E ≃L[ℝ] E) (c a h : ℝ) (n : ℕ) :
    MeasurableSet (jointFault Y F J c a h n) := by
  let start (i : ℕ) (g : G) := indices J c g (tick h i)
  let len (i : ℕ) (g : G) := cost (indices J c g) h i
  have hs (i) : Measurable (start i) := index_measurable hm _ _
  have hl (i) : Measurable (len i) := (hs (i+1)).sub (hs i)
  have eq : jointFault Y F J c a h n =
      ⋃ i ∈ Finset.range n, ⋃ k : ℕ, ⋃ m : ℕ,
        twice (shift Y k) F a m ×ˢ {g | start i g = k ∧ len i g = m} := by
    ext v
    simp only [jointFault,fault,Set.mem_ofPred_eq,mem_iUnion,mem_prod]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,start i v.2,len i v.2,he,rfl,rfl⟩
    rintro ⟨i,hi,k,m,hv,h₁,h₂⟩
    subst k m
    exact ⟨i,hi,hv⟩
  rw [eq]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun m =>
      ((p.shifted k).measurable_twice F a m).prod
        ((measurableSet_eq_fun (hs i) measurable_const).inter
          (measurableSet_eq_fun (hl i) measurable_const))

theorem count_sample (hm : ∀ i, Measurable (J i)) (h c : ℝ) (q : ℝ → ℝ) (n : ℕ) :
    Measurable (Skorokhod.sample h n ∘ counts q J c) :=
  Measurable.of_eval fun i => Measurable.comp
    (measurable_of_countable (fun n : ℕ => (n:ℝ)/q c))
    (index_measurable hm c (tick h i.val))

#print axioms Sample.joint_measurable

end NonLocalLib.Application.H3.Jump
