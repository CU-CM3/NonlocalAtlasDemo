module

public import NonLocalLib.Application.H3FifthUnbounded

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Choosing a total measurable version of the waiting process
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open NonLocalLib.Kernel.InverseClock
namespace Renewal
variable [Fintype I] {z a : I → ℝ} {Y : ℝ → Ω → I → ℝ} {D : W → I → ℝ}
variable {T : Ω → ℕ → ℝ} {N : Ω → ℝ → ℕ} {U : W → ℝ → ℝ} {q b : ℝ → ℝ}

variable {J : ℕ → Ω → ℝ} {g : ℝ → ℝ}

def good (J : ℕ → Ω → ℝ) :=
  {ω | (∀ n, 0 ≤ J n ω) ∧ ∀ m, ω ∈ Room J m}

theorem good_measurable (hm : ∀ n, Measurable (J n)) : MeasurableSet (good J) := by
  rw [good,Set.ofPred_and,Set.ofPred_forall,Set.ofPred_forall]
  exact (MeasurableSet.iInter (fun n => measurableSet_le measurable_const (hm n))).inter
    (MeasurableSet.iInter (measurable_room hm))

theorem Forward.good_ae [Nonempty I] (h : Forward I P Q b (totals J) U)
    (hm : ∀ j, Measurable (J j)) (hp : ∀ n, ∀ᵐ ω ∂P, 0 ≤ J n ω) (hq : Tendsto q atTop atTop)
    (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1)) (hc : Kinetic.ClockLaw Q U g β) :
    ∀ᵐ ω ∂P, ω ∈ good J :=
  (ae_all_iff.mpr hp).and (ae_all_iff.mpr (h.unbounded hm hq hk hc))

open scoped Classical in
def version (J : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  if ω ∈ good J then J n ω else 1

theorem version_measurable (hm : ∀ n, Measurable (J n)) (n : ℕ) :
    Measurable (version J n) := by
  classical
  exact Measurable.ite (good_measurable hm) (hm n) measurable_const

omit [MeasurableSpace Ω] in
theorem version_at (J : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    0 ≤ version J n ω ∧ ω ∈ Room (version J) n := by
  by_cases hω : ω ∈ good J
  · refine ⟨by simpa [version,hω] using hω.1 n,?_⟩
    obtain ⟨k,hk⟩ := hω.2 n
    exact ⟨k,by simpa [totals,version,hω] using hk⟩
  refine ⟨by simp [version,hω],n+1,?_⟩
  simp [totals,version,hω]

omit [IsProbabilityMeasure P] in
theorem version_values (h : ∀ᵐ ω ∂P, ω ∈ good J) (n : ℕ) :
    version J n =ᵐ[P] J n := by
  filter_upwards [h] with ω hω
  simp [version,hω]

theorem Forward.version_law (h : Forward I P Q b (totals J) U)
    (h₁ : ∀ᵐ ω ∂P, ω ∈ good J) :
    Forward I P Q b (totals (version J)) U := by
  intro a ha
  refine (h a ha).congr ?_ EventuallyEq.rfl
  intro c
  filter_upwards [h₁] with ω hω
  funext i
  simp [ordinary,totals,version,hω]

#print axioms Forward.version_law

end Renewal

end NonLocalLib.Application.H3Fifth
