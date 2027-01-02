module

public import NonLocalLib.Kernel.AscendingNecessary
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Kernel.JumpFormScale
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A common initial energy bound on a relative open ball
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

def Slope (Ω : Set X) (k : X × X → ℝ) (K : ℝ) (u : Space μ) :=
  ∀ y ∈ domain μ Ω k, energy k u ≤ energy k y + K*‖u-y‖

theorem disk_closed (μ : Measure X) (Ω : Set X) (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) :
    IsClosed (disk μ Ω k) := by
  apply IsSeqClosed.isClosed
  intro u x hu ht
  exact closed_limit Ω hm hk ht tendsto_const_nhds hu

theorem slope_closed (μ : Measure X) (Ω : Set X) (hm : Measurable k) (hk : ∀ z, 0 ≤ k z)
    (K : ℝ) : IsClosed {x : disk μ Ω k | Slope Ω k K x.val} := by
  apply IsSeqClosed.isClosed
  intro u x hu ht y hy
  have he : Tendsto (fun n => (u n).val) atTop (𝓝 x.val) := tendsto_subtype_rng.mp ht
  have hb : Tendsto (fun n => energy k y + K*‖(u n).val-y‖) atTop
      (𝓝 (energy k y+K*‖x.val-y‖)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (he.sub_const y).norm)
  exact (closed_limit Ω hm hk he hb (fun n => ⟨(u n).property.1,hu n y hy⟩)).2

theorem local_bound (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) (hn : (disk μ Ω k).Nonempty)
    (hall : ∀ u ∈ disk μ Ω k, ∃ K ≥ 0, Slope Ω k K u) :
    ∃ x ∈ disk μ Ω k, ∃ δ > 0, ∃ K ≥ 0,
      ∀ y ∈ disk μ Ω k, ‖y-x‖ < δ → Slope Ω k K y := by
  let _ : CompleteSpace (disk μ Ω k) := (disk_closed μ Ω hm hk).isComplete.completeSpace_coe
  have _ : Nonempty (disk μ Ω k) := hn.to_subtype
  let A := fun n : ℕ => {x : disk μ Ω k | Slope Ω k n x.val}
  have hA : ⋃ n, A n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨K,_,hK⟩ := hall _ x.property
    obtain ⟨n,hn⟩ := exists_nat_gt K
    refine mem_iUnion.mpr ⟨n,?_⟩
    intro y hy
    exact (hK y hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)))
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed (f := A)
    (fun n => slope_closed μ Ω hm hk n) hA
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨x.val,x.property,δ,hδ,n,by positivity,?_⟩
  intro y hy h
  exact hb (a := ⟨y,hy⟩) (by rw [mem_ball,Subtype.dist_eq,dist_eq_norm]; exact h)

end NonLocalLib.Kernel.JumpForm
