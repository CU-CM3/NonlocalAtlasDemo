module

public import NonLocalLib.Application.N4MeshSupport
public import NonLocalLib.Application.N4MeshMollify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactly supported bounded finite-energy functions belong to the completion
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s p L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}

open E6Continue.Density


theorem Sob.interior (hu : Sob μ s u) (ho : IsOpen Ω) (hk : HasCompactSupport u)
    (hs : tsupport u ⊆ Ω) (hb : ∀ x, |u x| ≤ B) : Solution μ s Ω u := by
  have out : ∀ x ∉ tsupport u, u x = 0 := fun _ hx => image_eq_zero_of_notMem_tsupport hx
  refine ⟨hu,Eventually.of_forall fun x hx => out x (mt (@hs x) hx),?_⟩
  intro ε he
  obtain ⟨δ,hδ,hsub⟩ := IsCompact.exists_cthickening_subset_open hk ho hs
  let r := fun n => min δ (E6Dissipation.ε n)
  have hr (n : ℕ) : 0 < r n := lt_min hδ (E6Dissipation.ε_pos n)
  let β : ℕ → ContDiffBump (0:E) := fun n =>
    ⟨r n/2,r n,half_pos (hr n),half_lt_self (hr n)⟩
  have ht : Tendsto (fun n => (β n).rOut) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hr n).le) (fun _ => min_le_right _ _) E6Dissipation.ε_lim
  let K := cthickening δ (tsupport u)
  have hK : IsCompact K := IsCompact.cthickening hk
  have hi := integrable_bounded (ν := μ) hk hu.meas hb out
  let v := fun n => smooth μ (β n) u
  have hd (n : ℕ) : ContDiff ℝ ∞ (v n) := (hu.smooth_diff hb hi (β n)).1
  have hT (n : ℕ) : tsupport (v n) ⊆ K :=
    smooth_subset μ (β := β n) (min_le_left _ _)
  have hv (n : ℕ) (x : E) : |v n x| ≤ B := (smooth_meas (μ := μ) (β n) hu.meas hb x).2
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (u x)) := by
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      ht (K := 2) _ hi.locallyIntegrable
    exact Eventually.of_forall fun n => (show r n ≤ 2*(r n/2) by linarith)
  have hout (n : ℕ) (x : E) (hx : x ∉ K) : v n x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@hT n x) hx)
  have hbase := compact_error hK hu.meas (fun n => (hd n).continuous.measurable) hb hv
    (fun x hx => out x (mt (fun h => mem_cthickening_of_dist_le x x δ _ h
      ((dist_self x).trans_le hδ.le)) hx)) hout hl
  have hh : Tendsto (fun n => size μ s (u-v n)) atTop (𝓝 0) := by
    simpa only [zero_add,size,Pi.sub_apply,v] using hbase.add (smooth_limit hu hb hi (β := β) hl)
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds he)).exists
  have hc : HasCompactSupport (v n) := hK.of_isClosed_subset (isClosed_tsupport _) (hT n)
  refine ⟨v n,⟨hd n,hc,(hT n).trans hsub⟩,⟨(hd n).continuous.measurable,?_,
    (hu.smooth_diff hb hi (β n)).2.1⟩,hn⟩
  exact (hd n).continuous.memLp_of_hasCompactSupport hc

#print axioms Sob.interior

end NonLocalLib.Application.N4.Conforming
