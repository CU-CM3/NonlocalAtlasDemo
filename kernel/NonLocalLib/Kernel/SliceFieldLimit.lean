module
public import NonLocalLib.Kernel.SliceLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded representatives and arbitrary strong L² competitors
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
variable {w : Body d → V} {z : ℕ → Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

variable [BorelSpace V] {x : SliceField U V}

/-- Select the representative only for the limit. No representatives of the
competitors need to have a common essential bound. -/
def BoundedVersion (x : SliceField U V) (w : Body d → V) (M : ℝ) : Prop :=
  Measurable w ∧ (∀ y ∉ U, w y = 0) ∧ (∀ y, ‖w y‖ ≤ M) ∧
    w =ᵐ[volume.restrict U] ⇑x

theorem has_version (hU : IsOpen U) (hM : 0 ≤ M)
    (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) :
    ∃ w, BoundedVersion x w M := by
  let S := U ∩ {y | ‖x y‖ ≤ M}
  have hs : MeasurableSet S := hU.measurableSet.inter
    (measurableSet_le (Lp.stronglyMeasurable x).measurable.norm measurable_const)
  refine ⟨S.indicator (⇑x),(Lp.stronglyMeasurable x).measurable.indicator hs,
    fun y hy => indicator_of_notMem (show y ∉ S from fun h => hy h.1) _,?_,?_⟩
  · intro y
    by_cases h : y ∈ S
    · rw [indicator_of_mem h]
      exact h.2
    rwa [indicator_of_notMem h,norm_zero]
  filter_upwards [ae_restrict_mem hU.measurableSet,hx] with y hy h
  exact indicator_of_mem (show y ∈ S from ⟨hy,h⟩) _

omit [BorelSpace V] in
theorem BoundedVersion.mem (hw : BoundedVersion x w M) : MemLp w 2 (volume.restrict U) :=
  (Lp.memLp x).ae_eq hw.2.2.2.symm

omit [BorelSpace V] in
theorem BoundedVersion.strong (hw : BoundedVersion x w M) (hU : IsOpen U)
    {v : ℕ → SliceField U V} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => eLpNorm (zeroOutside (v n)-w) 2 (volume.restrict U)) atTop (𝓝 0) := by
  refine (zero_limit hU hv).congr' (.of_forall fun n => ?_)
  exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hw.2.2.2.symm)

theorem BoundedVersion.cost (hw : BoundedVersion x w M) (hU : IsOpen U)
    (hj : Measurable J) (hf : Measurable (extend f)) (he : 0 < ε) (C : ℝ)
    (S : Set (Body d)) :
    P.potential S C J f ε w = P.potential S C J f ε (zeroOutside x) := by
  apply P.potential_congr hw.1 (zero_meas hU x) _ hj hf he
  filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hw.2.2.2] with y hy
  by_cases h : y ∈ U
  · rw [zeroOutside,indicator_of_mem h,hy h]
  rw [zeroOutside,indicator_of_notMem h,hw.2.1 _ h]

#print axioms has_version
#print axioms BoundedVersion.mem
#print axioms BoundedVersion.strong
#print axioms BoundedVersion.cost

end NonLocalLib.Kernel.SliceLimit
