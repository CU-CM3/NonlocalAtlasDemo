module

public import NonLocalLib.Application.H3JumpBlock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · Two ordered excursions in one observation cell

Expose the first threshold crossing. Condition on its exact index and
use independence of the entire future, including its maximum. The bound
multiplies the first crossing probability by the short-block bound.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

def crossed (Y : ℕ → Ω → E) (F : E ≃L[ℝ] E) (a : ℝ) (m k : ℕ) :=
  {ω | hit Y F a m ω = k} ∩ far Y F a k

def twice (Y : ℕ → Ω → E) (F : E ≃L[ℝ] E) (a : ℝ) (m : ℕ) :=
  ⋃ i : Fin (m+1), crossed Y F a m i.val ∩ escape (shift Y i.val) F a m

omit [MeasurableSpace Ω] in
theorem crossed_past (Y : ℕ → Ω → E) (F : E ≃L[ℝ] E) (a : ℝ) (m k : ℕ) :
    Past Y k (crossed Y F a m k) :=
  (hit_stops Y F.continuous.measurable a m k).inter (far_past Y F a k)

namespace Sample
variable (p : Sample P Y)
include p

omit [IsProbabilityMeasure P] in
theorem restart {S : Set Ω} (h : Past Y k S) (F : E ≃L[ℝ] E) (a : ℝ) (m : ℕ) :
    P.real (S ∩ escape (shift Y k) F a m) =
    P.real S * P.real (escape (shift Y k) F a m) := by
  let Z (j : ℕ) (x : Ici k → E) := x ⟨k+j,Nat.le_add_right _ _⟩
  let D := escape Z F a m
  have hm : MeasurableSet D := (escape_past Z F a m).measurable
    (fun _ => measurable_pi_apply _)
  have hh : IndepFun (history Y k) (future Y k) P :=
    p.indep.indepFun_set (Iio k) (Ici k) (Set.disjoint_left.mpr
      fun i h₁ h₂ => not_lt_of_ge (show k ≤ i from h₂) (show i < k from h₁)) p.meas
  obtain ⟨G,hG,rfl⟩ := h
  change P.real (_ ∩ future Y k ⁻¹' D) = P.real _ * P.real (future Y k ⁻¹' D)
  rw [measureReal_def,measureReal_def,measureReal_def,
    hh.measure_inter_preimage_eq_mul G D hG hm,ENNReal.toReal_mul]

theorem second (hη : 0 ≤ η) (hb : ∀ i, P.real (escape (shift Y i) F a m) ≤ η) :
    P.real (twice Y F a m) ≤ P.real (escape Y F a m)*η := by
  let H (i : Fin (m+1)) := crossed Y F a m i.val
  have hd : Pairwise (Function.onFun Disjoint H) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (Fin.ext (hi.1.symm.trans hj.1))
  have hm (i) : MeasurableSet (H i) := (crossed_past _ _ _ _ _).measurable p.meas
  have he : (⋃ i, H i) ⊆ escape Y F a m := by
    intro ω hω
    obtain ⟨i,hi⟩ := mem_iUnion.mp hω
    exact ⟨i.val,Nat.le_of_lt_succ i.isLt,hi.2⟩
  have hu := measureReal_mono (μ := P) he
  rw [measureReal_iUnion_fintype hd hm] at hu
  refine le_trans (measureReal_iUnion_fintype_le _) (le_trans ?_
    (mul_le_mul_of_nonneg_right hu hη))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change P.real (H i ∩ escape (shift Y i.val) F a m) ≤ _
  rw [p.restart (crossed_past _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (hb _) measureReal_nonneg

#print axioms second
end Sample

end NonLocalLib.Application.H3.Jump
