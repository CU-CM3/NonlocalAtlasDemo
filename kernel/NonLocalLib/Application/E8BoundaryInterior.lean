module

public import NonLocalLib.Application.E8BoundaryMollify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turning a smoothed function into an interior test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

open C10.Average

theorem moll_barrier (hm : Matches S 0 u) :
    ∀ᶠ k in atTop, Matches S 0 (moll k u) := by
  obtain ⟨δ,hd,hu⟩ := hm
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos hd))] with k hk
  change radius k < δ/2 at hk
  refine ⟨δ/2,half_pos hd,fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  apply integral_eq_zero_of_ae
  filter_upwards [inRadius n k] with z hz
  have h := mem_ball.mp hz
  rw [dist_zero_right] at h
  apply hu
  refine mem_thickening_iff.mpr ⟨y,hy,?_⟩
  change dist (x-z) y < δ
  have h' : dist (x-z) x = ‖z‖ := by rw [dist_comm,dist_eq_norm,sub_sub_cancel]
  linarith [dist_triangle (x-z) x y]

theorem interior_test (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : ContDiff ℝ ∞ u) (hm : Matches (frontier Ω) 0 u) : Test Ω (Ω.indicator u) := by
  obtain ⟨δ,hd,hu⟩ := hm
  have hi : tsupport (Ω.indicator u) ⊆ closure Ω := closure_mono support_indicator_subset
  have ht : tsupport (Ω.indicator u) ⊆ Ω := by
    intro x hx
    by_contra hn
    have hf : x ∈ frontier Ω := by rw [ho.frontier_eq];exact ⟨hi hx,hn⟩
    refine (notMem_tsupport_iff_eventuallyEq (f := Ω.indicator u) (x := x)).mpr ?_ hx
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hd _ hf)] with y hy
    by_cases h : y ∈ Ω
    · exact (indicator_of_mem h u).trans (hu y hy)
    · exact indicator_of_notMem h _
  refine ⟨?_,hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) hi,ht⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · apply hs.contDiffAt.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx] with y hy using indicator_of_mem hy _
  · have he := notMem_tsupport_iff_eventuallyEq.mp (mt (@ht x) hx)
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq he

end NonLocalLib.Application.E8.Boundary
