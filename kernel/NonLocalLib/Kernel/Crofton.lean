module
public import NonLocalLib.Kernel.ChartCover
public import NonLocalLib.Kernel.NullSlices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering a countably covered surface from the number of line intersections
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

theorem Covered.add_counts (hd : finrank ℝ E = k+1)
    {C : ℕ → Set E} {n : ℕ → E → E} (hc : ∀ i, Tangent (C i) (n i))
    (hp : Pairwise (Function.onFun Disjoint C)) (hs : (⋃ i, C i) ⊆ J)
    (h0 : surface k E (J \ ⋃ i, C i) = 0) (he : ‖e‖ = 1) :
    AEMeasurable (encounters e J) volume ∧ total e J = ∑' i, total e (C i) := by
  have ha := drop_shadow (null_projection hd he h0) J
  rw [sdiff_sdiff_cancel_left hs] at ha
  obtain ⟨hm,ht⟩ := encountered_union he (fun i => (hc i).borel) hp
    (fun i => ((hc i).coarea hd he).1)
  exact ⟨hm.congr ha.symm,(lintegral_congr_ae ha).trans ht⟩

theorem Covered.measurable (h : Covered k J) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) :
    AEMeasurable (encounters e J) volume := by
  obtain ⟨_,_,hc,hp,hs,h0⟩ := h.disjoint
  exact (Covered.add_counts hd hc hp hs h0 he).1

theorem Covered.crofton (h : Covered k J) (hd : finrank ℝ E = k+1)
    {σ : Measure (Directions E)} [SFinite σ] (hsig : CosineLaw k σ) :
    Measurable (counts J) ∧
      (∫⁻ e, counts J e ∂σ) = normalFactor k * surface k E J := by
  obtain ⟨C,n,hc,hp,hs,h0⟩ := h.disjoint
  have hsum : counts J = fun e => ∑' i, counts (C i) e := by
    funext e
    exact (Covered.add_counts hd hc hp hs h0 (mem_sphere_zero_iff_norm.mp e.property)).2
  have harea : surface k E J = ∑' i, surface k E (C i) := by
    have hsd := measure_sdiff_null (s:=J) h0
    rw [sdiff_sdiff_cancel_left hs, measure_iUnion hp fun i => (hc i).borel] at hsd
    exact hsd.symm
  have b i := (hc i).crofton hd hsig
  have hm i := (b i).1
  rw [hsum,harea]
  refine ⟨Measurable.tsum hm,?_⟩
  rw [lintegral_tsum (fun i => (hm i).aemeasurable),← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => (b i).2

theorem Covered.area (h : Covered k J) (hd : finrank ℝ E = k+1)
    {σ : Measure (Directions E)} [SFinite σ] (hsig : CosineLaw k σ) :
    (normalFactor k)⁻¹ * (∫⁻ e, counts J e ∂σ) = surface k E J := by
  have hp : 0 < normalFactor k :=
    ENNReal.ofReal_pos.mpr (mul_pos zero_lt_two (omega_pos k))
  rw [(h.crofton hd hsig).2,ENNReal.inv_mul_cancel_left hp.ne' ENNReal.ofReal_ne_top]

#print axioms Covered.add_counts
#print axioms Covered.measurable
#print axioms Covered.crofton
#print axioms Covered.area

end NonLocalLib.Kernel.Slicing
