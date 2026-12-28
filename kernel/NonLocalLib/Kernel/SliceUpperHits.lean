module

public import NonLocalLib.Kernel.SliceUpperRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The tangent at the origin and the finite jump windows -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}


theorem tangent (H : Potential f a b) (hc : ConcaveOn ℝ (Ici 0) f) :
    ∀ r ≥ 0, f r ≤ a*r := by
  intro r hr
  rcases hr.eq_or_lt with h|h
  · subst r; simp [H.origin]
  have ht : f r / r ≤ a := by
    apply ge_of_tendsto H.linear
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
      with t h₁ h₂
    have hp : 0 < t := h₁
    have hs : t < r := h₂
    have hl := hc.slope_anti_adjacent (show (0:ℝ) ∈ Ici 0 from le_rfl) hr hp hs
    rw [H.origin,sub_zero,sub_zero,div_le_div_iff₀ (by linarith) hp] at hl
    apply (div_le_div_iff₀ h hp).mpr
    linarith
  exact (div_le_iff₀ h).mp ht

open scoped Classical

def hits (S : Finset ℝ) (h : ℝ) := ⋃ y ∈ S, Icc (y-h) y

theorem hits_meas (S : Finset ℝ) (h : ℝ) : MeasurableSet (hits S h) :=
  S.finite_toSet.measurableSet_biUnion (fun _ _ => measurableSet_Icc)

theorem hits_cost (S : Finset ℝ) (h : ℝ) :
    volume (hits S h) ≤ ENNReal.ofReal ((S.card:ℝ) * h) := by
  refine (measure_biUnion_finset_le S (fun y => Icc (y-h) y)).trans ?_
  simp [Real.volume_Icc,ENNReal.ofReal_mul,Finset.sum_const,nsmul_eq_mul]

theorem avoid (R : Derivative D u) (hs : D.OrdConnected) (hb : BddAbove D) (hx : x ∈ D)
    (ht : x ∉ hits (insert (sSup D) R.J) h) :
    Icc x (x+h) ⊆ smoothSet R := by
  have he (y : ℝ) (hy : y ∈ insert (sSup D) R.J) (hk : x ≤ y) : x+h < y := by
    by_contra! h'
    exact ht (mem_iUnion₂.mpr ⟨y,hy,by constructor <;> linarith⟩)
  have hu := he (sSup D) (Finset.mem_insert_self _ _) (le_csSup hb hx)
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_lt_csSup ⟨x,hx⟩ hu
  intro y hy
  refine ⟨hs.out hx hz ⟨hy.1,hy.2.trans hz'.le⟩,?_⟩
  exact fun hh' => (he y (Finset.mem_insert_of_mem hh') hy.1).not_ge hy.2

#print axioms tangent
#print axioms hits_meas
#print axioms hits_cost
#print axioms avoid
end NonLocalLib.Kernel.SliceLimit
