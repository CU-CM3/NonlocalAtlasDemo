module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierBridge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · a strict edge out of any proper maximum set
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {J : Type*} [Fintype J] {d : ℕ} {h : ℝ}

theorem propagate {V : J → Vec d} {a : Vec d → Vec d → ℝ} (hc : Connected V h)
    (ha : ∀ i j, 0 ≤ a (V i) (V j))
    (hp : ∀ i j, dist (V j) (V i) < h → 0 < a (V i) (V j)) (l : J)
    (v : Vec d → ℝ) (hl : v (V l) = 0)
    (hs : ∀ i, 0 < v (V i) → ∑ j, a (V i) (V j)*(v (V j)-v (V i)) = 0) :
    ∀ i, v (V i) ≤ 0 := by
  intro k
  by_contra! h
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset J)
    (fun i => v (V i)) ⟨k,Finset.mem_univ k⟩
  have hmax (i : J) : v (V i) ≤ v (V m) := hm i (Finset.mem_univ i)
  have ht := h.trans_le (hmax k)
  let A := {i | v (V i) = v (V m)}
  have hne : Aᶜ.Nonempty := ⟨l,fun he => ht.ne (hl.symm.trans he)⟩
  obtain ⟨i,hi,j,hj,hd⟩ := hc A ⟨m,rfl⟩ hne
  have he : v (V i) = v (V m) := hi
  have hj' : v (V j) < v (V i) := he.symm ▸ lt_of_le_of_ne (hmax j) hj
  have hneg : ∑ j, a (V i) (V j)*(v (V j)-v (V i)) < 0 := by
    refine Finset.sum_neg' (fun r _ => mul_nonpos_of_nonneg_of_nonpos (ha i r)
      (sub_nonpos.mpr ((hmax r).trans he.ge))) ?_
    exact ⟨j,Finset.mem_univ _,mul_neg_of_pos_of_neg (hp i j hd) (sub_neg.mpr hj')⟩
  exact hneg.ne (hs _ (ht.trans_le he.ge))

end NonLocalLib.Application.G8.PowerBarrier
