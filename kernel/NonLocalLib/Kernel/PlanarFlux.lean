module
public import NonLocalLib.Kernel.PlanarSigns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal components against genuine affine surface area
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing.Faces
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} {K : Set E}
variable {ι : Type*}
variable [MeasurableSpace E] (P : Faces K ι)
variable [FiniteDimensional ℝ E] [BorelSpace E] {f : E → ℝ}

theorem read_integral (he : ‖e‖ = 1) (hf : Measurable f) (i : ι) :
    (∫ z, P.readFace e f i z) =
      ⟪P.n i,e⟫ * ∫ x in P.piece i, f x ∂area (P.n i) (P.level i) := by
  by_cases h : ⟪P.n i,e⟫ = 0
  · simp [readFace,h,orientation]
  unfold readFace
  rw [integral_const_mul,projected_integral (P.unit i) he h (P.level i)
    (hf.indicator (P.meas i)),integral_indicator (P.meas i),← mul_assoc]
  have hh : orientation ⟪P.n i,e⟫ * |⟪P.n i,e⟫| = ⟪P.n i,e⟫ := by
    rcases lt_or_gt_of_ne h with hn|hp
    · simp [orientation,hn,not_lt.mpr hn.le,abs_of_neg hn]
    simp [orientation,hp,abs_of_pos hp]
  rw [hh]

theorem read_integrable (he : ‖e‖ = 1) (i : ι)
    (hi : IntegrableOn f (P.piece i) (area (P.n i) (P.level i))) :
    Integrable (P.readFace e f i) volume := by
  by_cases h : ⟪P.n i,e⟫ = 0
  · have ha : P.readFace e f i = fun _ => 0 := by funext z; simp [readFace,h,orientation]
    rw [ha]
    exact integrable_zero _ _ _
  exact (projected_integrable (P.unit i) he h (P.level i)
    ((integrable_indicator_iff (P.meas i)).mpr hi)).const_mul _

variable [Fintype ι]

theorem chords_sum (he : ‖e‖ = 1) (hk : IsCompact K)
    (hc : Convex ℝ K) (hne : (interior K).Nonempty) (f : E → ℝ) :
    ∀ᵐ z : Screen e ∂volume, inward K e f z = ∑ i, P.readFace e f i z := by
  filter_upwards [positive_chord he hk hc hne,P.nonparallel he] with z hz ht
  rcases (chord K e z).eq_empty_or_nonempty with h|h
  · have hmiss (i) : crossing e (P.n i) (P.level i) z ∉ P.piece i := by
      intro hy
      have hg : (chord K e z).Nonempty :=
        ⟨(P.level i - ⟪P.n i,z.val⟫)/⟪P.n i,e⟫,P.member i hy⟩
      exact hg.ne_empty h
    simp [inward,h,readFace,indicator_of_notMem (hmiss _)]
  have hx := fun i => P.on_line he z (hz h) f i (ht i)
  obtain ⟨ha,hb⟩ := endpoints he hk z h
  simp_rw [hx]
  rw [Finset.sum_sub_distrib,P.total _ ha,P.total _ hb,inward]

theorem face_integral (he : ‖e‖ = 1) (hk : IsCompact K)
    (hc : Convex ℝ K) (hne : (interior K).Nonempty) (hf : Measurable f)
    (hi : ∀ i, IntegrableOn f (P.piece i) (area (P.n i) (P.level i))) :
    component K e f = ∑ i, ⟪P.n i,e⟫ * ∫ x in P.piece i, f x ∂area (P.n i) (P.level i) := by
  rw [component,integral_congr_ae (P.chords_sum he hk hc hne f),
    integral_finsetSum _ (fun i _ => P.read_integrable he i (hi i))]
  exact Finset.sum_congr rfl fun i _ => P.read_integral he hf i

#print axioms read_integral
#print axioms read_integrable
#print axioms chords_sum
#print axioms face_integral

end NonLocalLib.Kernel.Slicing.Faces
