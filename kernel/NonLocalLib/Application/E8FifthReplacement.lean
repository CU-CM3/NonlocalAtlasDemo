module

public import NonLocalLib.Application.E8FifthCommon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · Using one family of good representatives

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Replacing the observation point on a null set leaves every
integral unchanged. This converts the common-measure statement
into a pointwise one without assuming spatial continuity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℝ} {W V : ℝ → X → ℝ}

variable {E : Energy μ H}

namespace Replacement
variable (R : Replacement μ)

def kernel (G : X → X → ℝ) := fun x y => G (R.p x) (R.p y)
def data (u : ℝ → X → ℝ) := fun t x => u t (R.p x)

theorem row (G : X → X → ℝ) (x : X) :
    R.kernel G x =ᵐ[μ] G (R.p x) := by
  filter_upwards [R.same] with y hy
  simp only [kernel,hy,id]

theorem slice (u : ℝ → X → ℝ) (t : ℝ) :
    R.data u t =ᵐ[μ] u t := by
  filter_upwards [R.same] with y hy
  simp only [data,hy,id]

theorem green (h : Green μ G K) : Green μ (R.kernel G) K := by
  refine ⟨h.pos,h.meas.comp ((R.meas.comp measurable_fst).prodMk (R.meas.comp measurable_snd)),
    fun _ _ => h.nonneg _ _,?_,fun _ _ => h.symm _ _,?_,?_,?_⟩
  · intro x
    filter_upwards [R.row G x,h.positive (R.p x)] with y hy hz
    exact hz.trans_eq hy.symm
  · intro x
    exact (h.row _).congr (R.row G x).symm
  · intro x
    exact (integral_congr_ae (R.row G x)).le.trans (h.total _)
  intro ε hε
  obtain ⟨B,hB,hb⟩ := h.tight ε hε
  refine ⟨B,hB,fun x => le_trans (le_of_eq ?_) (hb (R.p x))⟩
  apply integral_congr_ae
  filter_upwards [R.row G x] with y hy
  simp only [hy]

theorem integral (G : X → X → ℝ) (f : X → ℝ) (x : X) :
    potential μ (R.kernel G) f x = potential μ G f (R.p x) := by
  apply integral_congr_ae
  filter_upwards [R.row G x] with y hy
  simp only [hy]

theorem original (G : X → X → ℝ) (u : ℝ → X → ℝ) (t : ℝ) (x : X) :
    potential μ (R.kernel G) (R.data u t) x = potential μ G (u t) (R.p x) := by
  rw [R.integral]
  apply integral_congr_ae
  filter_upwards [R.slice u t] with y hy
  simp only [hy]

theorem equation (hu : Strong E G m u) (hm : 1 < m)
    (h : ∀ x, RegularAt μ G m u (R.p x)) :
    Equation μ (R.kernel G) m (R.data u) := by
  refine ⟨fun t ht => (hu.meas t ht).comp R.meas,fun t ht x => (h x).positive t ht,
    fun t ht => (hu.int t ht).congr (R.slice _ _).symm,?_,?_,?_⟩
  · intro t ht x
    refine ((h x).row _ ht).congr ?_
    filter_upwards [R.slice u t,R.row G x] with y hy hy'
    simp only [hy,hy']
  · intro a b ha _ x
    have hc : ContinuousOn (fun t => u t (R.p x)) (Icc a b) :=
      (h x).cont.mono (fun _ ht => ha.trans_le ht.1)
    exact (hc.rpow_const (p:=m) (fun _ _ => Or.inr (zero_le_one.trans hm.le))).integrableOn_Icc
  intro a b ha hb x
  rw [R.original,R.original]
  exact (h x).identity _ _ ha hb

theorem active (ha : Active μ u) : Active μ (R.data u) := by
  obtain ⟨t,ht,h⟩ := ha
  exact ⟨t,ht,h.trans_eq (integral_congr_ae (R.slice _ _)).symm⟩

end Replacement

theorem Strong.representative [IsFiniteMeasure μ] (hu : Strong E G m u) (hm : 1 < m)
    (ha : Active μ u) : ∃ R : Replacement μ,
      Equation μ (R.kernel G) m (R.data u) ∧ ScaleOrder m (R.data u) := by
  obtain ⟨R,h⟩ := hu.choose hm ha
  exact ⟨R,R.equation hu hm (fun x => (h x).1),fun _ _ ha hb x => (h x).2 _ _ ha hb⟩

#print axioms Strong.representative

end NonLocalLib.Application.E8Fifth
