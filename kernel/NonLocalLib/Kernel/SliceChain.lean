module

public import NonLocalLib.Kernel.SliceData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Arbitrarily fine chains below the liminf with prescribed fidelity -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

/-- Values on a suitable grid approximate the zero extension on the
whole enclosing interval. Only bonds with both endpoints in D count. -/
structure Chain (D : Set ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ) (M A B L ε : ℝ) where
  P : Grid A B
  small : P.h ≤ ε
  w : ℕ → ℝ
  d : ℕ → ℝ
  bound : ∀ i, |d i| ≤ 2*M
  consistent : ∀ i, Icc (P.t (i+1)-P.h) (P.t (i+1)+P.h) ⊆ D →
    d i = w (i+1) - w i
  cost : P.sumCost f d ≤ L + ε
  close : diff A P.stop (P.piece w) (D.indicator u) ≤ (2+(B+1-A))*ε

def lowerLimit (D : Set ℝ) (f : ℝ → ℝ) (s : ℕ → ℝ) (z : ℕ → ℝ → ℝ) :=
  liminf (fun n => action D f (s n) (z n)) atTop

theorem Data.lower_nonneg (T : Data D f M A B s z u) (H : Potential f a b) :
    0 ≤ lowerLimit D f s z := by
  obtain ⟨_,ht⟩ := T.energy
  exact le_liminf_of_le (isCoboundedUnder_ge_of_le _ ht)
    (Eventually.of_forall fun n => integral_nonneg (H.rate_pos (T.step n) _))

theorem Data.pick (T : Data D f M A B s z u)
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∃ n, s n < r ∧ diff A (B+1) (bounded D M (z n)) (D.indicator u) < δ ∧
      action D f (s n) (z n) < lowerLimit D f s z + δ := by
  obtain ⟨_,ht⟩ := T.energy
  have hf := frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le _ ht)
    (show lowerLimit D f s z < lowerLimit D f s z + δ by linarith)
  obtain ⟨n,hn,hi,hc⟩ := (hf.and_eventually
    ((T.small.eventually (gt_mem_nhds hr)).and (T.close.eventually (gt_mem_nhds hδ)))).exists
  exact ⟨n,hi,hc,hn⟩

theorem diff_symm (A B : ℝ) (v u : ℝ → ℝ) : diff A B v u = diff A B u v :=
  integral_congr_ae (Eventually.of_forall fun _ => abs_sub_comm _ _)

theorem chain_from_offset {g : ℝ → ℝ} (P : Grid A B)
    (hD : MeasurableSet D) (hm : 0 ≤ M) (H : Potential f a b)
    (hu : Integrable (D.indicator u)) (hg : Continuous g)
    (ha : diff A (B+1) (D.indicator u) g ≤ ε)
    (he : 0 < ε) (hp : P.h ≤ ε) (ho : Oscillation A B P.h ε g)
    {c : ℝ} (hc : 0 < c) (hL : L+ε ≤ c*ε) (hv : Measurable v) (hd : D ⊆ Ioo A B)
    (hk : action D f P.h v + c * diff A (B+1) (bounded D M v) g < L+ε) :
    ∃ W : Chain D f u M A B L ε, W.P.h = P.h := by
  obtain ⟨r,hr,ht⟩ := select_chain P H hD hd hv hg hc hk
  let w := fun i => bounded D M v (P.t i+r)
  let d := fun i => bond D P.h (bounded D M v) (P.t i+r)
  let R := P.h * ∑ i ∈ Finset.range P.N, |w i-g (P.t i+r)|
  change P.sumCost f d + c*R < L+ε at ht
  have hR : 0 ≤ R := mul_nonneg P.pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hR' : R ≤ ε := le_of_mul_le_mul_left (by linarith [P.cost_pos H d]) hc
  have hc' : P.sumCost f d ≤ L+ε := by linarith [mul_nonneg hc.le hR]
  refine ⟨⟨P,hp,w,d,fun _ => bond_abs hm _ _ _ _,?_,hc',?_⟩,rfl⟩
  · intro i hi
    rw [P.succ] at hi
    have hx := hi (show P.t i+r ∈ Icc (P.t i+P.h-P.h) (P.t i+P.h+P.h) by
      exact ⟨by linarith [hr.1],by linarith [hr.2,P.pos]⟩)
    have hy := hi (show P.t i+r+P.h ∈ Icc (P.t i+P.h-P.h) (P.t i+P.h+P.h) by
      exact ⟨by linarith [hr.1,P.pos],by linarith [hr.2]⟩)
    unfold d w bond
    rw [ite_eq_left ⟨hx,hy⟩,P.succ,add_right_comm (P.t i) r P.h]
  · have hh : IntegrableOn g (Icc A P.stop) := hg.integrableOn_Icc
    refine (diff_triangle (piece_integrable P w) (hh.mono_set Ioc_subset_Icc_self)
      hu.integrableOn).trans ?_
    have hh' := (diff_mono hu.integrableOn
      (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self) P.end_le).trans ha
    rw [diff_symm] at hh'
    have h₀ : diff A P.stop (P.piece w) g ≤ R+(B+1-A)*ε := P.close hr w hg he ho
    linarith only [h₀,hh',hR']

#print axioms Data.lower_nonneg
#print axioms Data.pick
#print axioms chain_from_offset
end NonLocalLib.Kernel.SliceLimit
