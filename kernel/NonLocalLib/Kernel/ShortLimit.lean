module
public import NonLocalLib.Kernel.LineLimits
public import NonLocalLib.Kernel.SliceWindowLimit
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-endpoint limit without a uniform chord length
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)
variable [BorelSpace V] [SecondCountableTopology V]

theorem Projection.short_limit (hq : ‖q‖ = 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hn : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hconv : Convex ℝ O) (hs : shortChords U)
    (hfin : P.insideCost (bondMeasure d C J) (direction q) O a b w < ∞) :
    Tendsto (fun n => P.paired U C J f (δ n) w) atTop
      (𝓝 (P.insideCost (bondMeasure d C J) (direction q) U a b w)) := by
  refine tendsto_of_le_liminf_of_limsup_le
    (P.core_lower hq hC hK hj hJ hn hc hf ha hr ht hU hb hd hdl hw hu hM hm (fun _ => hw) (by simp)) ?_
  have : IsFiniteMeasure (volume.restrict O) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB.measure_lt_top⟩
  have huO : MemLp w 2 (volume.restrict O) :=
    MemLp.of_bound hw.aestronglyMeasurable M (.of_forall hm)
  obtain ⟨_,G,_,hG,hGc⟩ := P.finite_family hq hC hK hj hJ hc hf ha hr ht hO hB hw huO hM hm hfin
  have H := extended hc hf ha hr ht
  have htan := tangential_limit hc hf ha hr ht
  let μ := lineMeasure (bondMeasure d C J) (direction q)
  let E := fun n => P.pairRows U q (extend f) w (δ n)
  have hm' (n) : Measurable (E n) := (P.pairRows_meas H hU hq C hj hw (hd n)).1
  have hb' (n) : E n ≤ᵐ[μ] G := by
    filter_upwards [P.pairRows_upper H htan hq hO hB hconv hC hK hJ hw huO (hd n),hG] with p hp hg
    exact (P.pairRows_mono (subset_closure.trans hi) q (extend f) w (δ n) p).trans (hp.trans hg)
  have he : (fun n => P.paired U C J f (δ n) w) = fun n => ∫⁻ p, E n p ∂μ := by
    funext n
    exact ((P.pairRows_meas H hU hq C hj hw (hd n)).2.trans (P.paired_extend (hd n) C J f w)).symm
  rw [he]
  exact (limsup_lintegral_le G hm' hb' (hGc.trans_lt hfin).ne).trans
    (lintegral_mono_ae (P.pairRows_limit H htan hq hU hb hC hK hJ hw hu hd hdl hs))

#print axioms Projection.short_limit

end NonLocalLib.Kernel.SliceLimit
