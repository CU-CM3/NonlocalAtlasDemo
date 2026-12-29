module
public import NonLocalLib.Application.P18DiskMotion
public import NonLocalLib.Kernel.LawContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Extension of the tested physical equation to initial time
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}
variable {load X V A : ℝ → SliceField U ℝ}

theorem reaction_continuous (hU : IsOpen U) (S : Set (Body 2))
    (H : Law f p a b) (k : Radial) (v : SliceField U ℝ) :
    Continuous (fun u : SliceField U ℝ => ⟪reaction hU S H k u,v⟫) := by
  let D := (Antiplane.bonds k).operator hU.measurableSet S
  refine ((law_pair H (D v)).comp D.continuous).congr ?_
  intro u
  exact ((squareLaw H).pairing D u v).symm

/-- C² motion with the force identity imposed only for 0 < t ≤ T, as in (2.9). -/
structure Evolution (ρ T : ℝ) (load : ℝ → SliceField U ℝ) (S : Set (Body 2))
    (J p : ℝ → ℝ) (ε : ℝ) (X V A : ℝ → SliceField U ℝ) : Prop where
  velocity : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (V t) (Icc 0 T) t
  acceleration : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (A t) (Icc 0 T) t
  continuous : ContinuousOn A (Icc 0 T)
  equation : ∀ t ∈ Ioc 0 T, ⇑(load t - ρ • A t) =ᵐ[volume.restrict U]
    diskGradient S J p ε (zeroOutside (X t))

theorem Evolution.motion (h : Evolution ρ T load S J p ε X V A)
    (hT : 0 < T) (hload : ContinuousOn load (Icc 0 T))
    (hU : IsOpen U) (hS : MeasurableSet S) (H : Law f p a b)
    (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K) (he : 0 < ε) :
    Motion ρ T load (physicalEnergy U S J f ε) X V A (fun t => load t - ρ • A t) := by
  let k := sample he hj hJ
  have hc : ContinuousOn X (Icc 0 T) := fun t ht => (h.velocity t ht).continuousWithinAt
  have ha : ContinuousOn (fun t => load t - ρ • A t) (Icc 0 T) :=
    hload.sub ((continuousOn_const (c := ρ)).smul h.continuous)
  refine ⟨h.velocity,h.acceleration,?_,fun t _ => sub_add_cancel _ _,
    fun _ _ => ENNReal.toReal_nonneg⟩
  intro t ht
  have hg : load t - ρ • A t = reaction hU S H k (X t) := by
    apply ext_inner_right ℝ
    intro v
    have hl := (ha.inner (𝕜 := ℝ) (continuousOn_const (c := v)) t ht).mono Ioc_subset_Icc_self
    have hr := ((reaction_continuous hU S H k v).comp_continuousOn hc t ht).mono
      Ioc_subset_Icc_self
    have hcl : t ∈ closure (Ioc 0 T) := by rwa [closure_Ioc hT.ne]
    have := mem_closure_iff_nhdsWithin_neBot.mp hcl
    refine tendsto_nhds_unique_of_eventuallyEq hl hr ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact DFunLike.congr_fun ((disk_first_variation hU hS H hj hJ he (h.equation s hs)).unique
      (physical_derivative hU S H k (X s))) v
  rw [hg]
  exact physical_derivative hU S H k _

#print axioms reaction_continuous
#print axioms Evolution.motion

end NonLocalLib.Application.P18.ScalarSections
