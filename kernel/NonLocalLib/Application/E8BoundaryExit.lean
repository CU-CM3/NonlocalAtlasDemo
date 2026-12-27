module

public import NonLocalLib.Application.E8BoundaryPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exit from the domain forces a zero sample of every test

One common mesh is chosen from the compact support. The null set for equality on Ω is pulled back by translations before picking a point depending on x.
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

variable {q : ℝ} {i j : ℕ}

def Outside (Ω : Set X) (v : X) := ∀ x ∈ Ω, x+v ∉ Ω

theorem outside_exists [NeZero n] (hb : Bornology.IsBounded Ω) : ∃ v, Outside Ω v := by
  obtain ⟨b,h⟩ := (isBounded_iff_subset_closedBall (0 : X)).mp hb
  obtain ⟨v,hv⟩ := NormedSpace.exists_lt_norm ℝ X (2*b)
  refine ⟨v,?_⟩
  intro x hx hy
  have hx' := mem_closedBall.mp (h hx)
  have hy' := mem_closedBall.mp (h hy)
  rw [dist_zero_right] at hx' hy'
  have ht := norm_sub_le (x+v) x
  rw [add_sub_cancel_left] at ht
  linarith

theorem exit_sample (ho : IsOpen Ω) (hv : Outside Ω v) (ht : Test Ω u) :
    ∃ k, ∀ x ∈ Ω, ∃ i < 2^k, point v k i x ∈ Ω ∧ u (point v k i x) = 0 := by
  obtain ⟨δ,hd,ha⟩ := ht.compact.isCompact.exists_thickening_subset_open ho ht.interior
  obtain ⟨k,hk⟩ := step_small v hd
  refine ⟨k,?_⟩
  intro x hx
  by_contra! h
  have he (j : ℕ) (hj : j ≤ 2^k) : point v k j x ∈ Ω := by
    induction j with
    | zero => rwa [point_zero]
    | succ j ih =>
      have hi : j < 2^k := hj
      have hm := ih hi.le
      have hs : point v k j x ∈ tsupport u := subset_tsupport u (h j hi hm)
      apply ha
      refine mem_thickening_iff.mpr ⟨_,hs,?_⟩
      rw [point_succ,dist_eq_norm,add_sub_cancel_left]
      exact hk
  apply hv x hx
  rw [← point_end v x k]
  exact he _ le_rfl

theorem sample_ae (ho : IsOpen Ω) (hv : Outside Ω v) (ht : Test Ω u)
    (he : f =ᵐ[volume.restrict Ω] (fun x => 1-u x)) :
    ∃ k, ∀ᵐ x ∂volume, x ∈ Ω → ∃ i < 2^k, f (point v k i x) = 1 := by
  obtain ⟨k,hk⟩ := exit_sample ho hv ht
  have h : ∀ᵐ x ∂volume, ∀ i : ℕ, point v k i x ∈ Ω →
      f (point v k i x) = 1-u (point v k i x) := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_add_right volume ((i:ℝ) • step v k)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' ho.measurableSet).mp he)
  refine ⟨k,?_⟩
  filter_upwards [h] with x hx hx'
  obtain ⟨i,hi,hp,hu⟩ := hk x hx'
  exact ⟨i,hi,by rw [hx i hp,hu,sub_zero]⟩

end NonLocalLib.Application.E8.Boundary
